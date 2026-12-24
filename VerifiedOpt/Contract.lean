import VerifiedOpt.Run
import VerifiedOpt.Spec

/-! Vocabulary for contracts, stated on machine states only. Nothing in a final
statement refers to the symbolic checker. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt

/-- Bytes that a function may use below the stack pointer. -/
def stackBudget : Nat := 256

structure Stack (s : State) (sp : Nat) : Prop where
  reg : Machine.RiscV.read s 2 = sp
  aligned : sp % 16 = 0
  room : stackBudget ≤ sp
  top : sp ≤ s.memory.length

/-- `n` bytes of RAM at a word-aligned address. -/
structure Buffer (s : State) (p n : Nat) : Prop where
  aligned : p % 4 = 0
  inside : p + n ≤ s.memory.length
  nowrap : p + n ≤ 2^32

def Apart (p n q m : Nat) : Prop := p + n ≤ q ∨ q + m ≤ p

/-- Little-endian unsigned halfword `i` of the buffer at `p`. -/
def half (s : State) (p i : Nat) : Nat :=
  byteAt s.memory (p + 2*i) + byteAt s.memory (p + (2*i + 1)) * 256

/-- An aligned access inside the given ranges. Stores need a writable range. -/
def Access (reads writes : List (Nat × Nat)) : Event → Prop
  | .load a n => a % n = 0 ∧ ∃ r ∈ reads ++ writes, r.1 ≤ a ∧ a + n ≤ r.1 + r.2
  | .store a n _ => a % n = 0 ∧ ∃ r ∈ writes, r.1 ≤ a ∧ a + n ≤ r.1 + r.2
  | .fence .. => False

/-- A return to the caller. `reads` and `writes` list `(start, length)` ranges.
Nothing outside `writes` changes, and every access is aligned and in range. -/
structure Returned (ra : Nat) (reads writes : List (Nat × Nat)) (s t : State) : Prop where
  pc : t.pc = ra
  live : (t.halted || t.trap.isSome) = false
  /-- sp, gp, tp and s0 to s11 -/
  saved : frame t = frame s
  size : t.memory.length = s.memory.length
  memory : ∀ i, (∀ r ∈ writes, i < r.1 ∨ r.1 + r.2 ≤ i) → t.memory[i]? = s.memory[i]?
  events : ∃ new, t.events = s.events ++ new ∧ ∀ e ∈ new, Access reads writes e

theorem Clean.returned {C : Shape} {base : Nat → Nat} {ra : Nat} {s t : State}
    {reads writes : List (Nat × Nat)} (h : Clean C base ra s t)
    (hw : ∀ j, (C.at j).writable = true → (base j, (C.at j).size) ∈ writes)
    (hr : ∀ j, (C.at j).size = 0 ∨ (base j, (C.at j).size) ∈ reads ++ writes) :
    Returned ra reads writes s t := by
  refine ⟨h.pc, h.live, h.saved, h.size, fun i hi => h.memory i fun j hj => hi _ (hw j hj), ?_⟩
  obtain ⟨new, h1, h2⟩ := h.events
  refine ⟨new, h1, fun e he => ?_⟩
  have q := h2 e he
  cases e with
  | load a n =>
    obtain ⟨pos, al, j, q1, q2⟩ := q
    rcases hr j with z | m
    · omega
    · exact ⟨al, _, m, q1, q2⟩
  | store a n v =>
    obtain ⟨_, al, j, w, q1, q2⟩ := q
    exact ⟨al, _, hw j w, q1, q2⟩
  | fence => exact q

/-! ## Linking a state to the checker -/

def envOf (C : Shape) (s : State) (B : Nat → Nat) : Env where
  reg r := if h : r < 32 then Machine.RiscV.read s ⟨r, h⟩ else 0
  base := B
  byte j o := if o < (C.at j).size then byteAt s.memory (B j + o) else 0

theorem envOf_reg (C : Shape) (s : State) (B : Nat → Nat) (r : Reg) :
    (envOf C s B).reg r.val = Machine.RiscV.read s r := by
  simp [envOf, r.isLt]

theorem placed_of {C : Shape} {s : State} {B : Nat → Nat}
    (lt : ∀ j, B j < 4294967296)
    (inside : ∀ j, B j + (C.at j).size ≤ s.memory.length)
    (below : ∀ j, B j + (C.at j).size ≤ 4294967296)
    (aligned : ∀ j, B j % (C.at j).align = 0)
    (apart : ∀ i j, i ≠ j → (C.at i).writable = true →
      B i + (C.at i).size ≤ B j ∨ B j + (C.at j).size ≤ B i)
    (caps : ∀ j o, o < (C.at j).size → byteAt s.memory (B j + o) ≤ C.cap j o) :
    Placed C (envOf C s B) s.memory where
  ok := by
    refine ⟨fun r => ?_, lt, fun j o => ?_⟩
    · simp only [envOf]
      split
      · exact read_small ..
      · decide
    · simp only [envOf]
      split
      next h => exact caps j o h
      · exact Nat.zero_le _
  inside := inside
  below := below
  aligned := aligned
  apart := apart
  init := by
    intro j o h
    simp only [envOf, h, ↓reduceIte]

/-! ## Expected values, computed with the checker's own operations -/

def cell (cap : Caps) (j off w : Nat) : V := mk cap (bytesE j off w) 4294967295

/-- Halfword `i` of region `j`. -/
def halfV (cap : Caps) (j i : Nat) : V := cell cap j (2*i) 2

theorem halfV_ok {C : Shape} {ρ : Env} {s : State} (pl : Placed C ρ s.memory)
    {j i : Nat} (h : 2*i + 2 ≤ (C.at j).size) :
    (halfV C.cap j i).Holds ρ (half s (ρ.base j) i) := by
  have e : (bytesE j (2*i) 2).val ρ = half s (ρ.base j) i := by
    rw [val_bytesE]
    simp only [bytes, half, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one,
      pl.init j (2*i) (by omega), pl.init j (2*i+1) (by omega)]
  have a := byteAt_lt s.memory (ρ.base j + 2*i)
  have b := byteAt_lt s.memory (ρ.base j + (2*i + 1))
  have lt : half s (ρ.base j) i < 65536 := by unfold half; omega
  exact mk_ok pl.ok (by rw [e]; omega) (by omega)

def dotV (cap : Caps) (j : Nat) : List Nat → Nat → V
  | [], _ => const 0
  | c :: h, i => addV cap (mulV cap (const c) (halfV cap j i)) (dotV cap j h (i+1))

theorem dotV_ok {C : Shape} {ρ : Env} {s : State} (pl : Placed C ρ s.memory) {j : Nat} :
    ∀ (h : List Nat) (i : Nat), (∀ c ∈ h, c < 4294967296) → 2*(i + h.length) ≤ (C.at j).size →
    (dotV C.cap j h i).Holds ρ (Spec.dot h (half s (ρ.base j)) i % 4294967296) := by
  intro h
  induction h with
  | nil => intro i _ _; exact const_ok (by decide)
  | cons c h ih =>
    intro i hc hs
    simp only [List.length_cons] at hs
    have a := mulV_ok pl.ok (const_ok (ρ := ρ) (hc c (List.mem_cons_self ..)))
      (halfV_ok pl (j := j) (i := i) (by omega))
    have b := ih (i+1) (fun c h => hc c (List.mem_cons_of_mem _ h)) (by omega)
    have r := addV_ok pl.ok a b
    rw [← Nat.add_mod] at r
    exact r

theorem dot_le {h : List Nat} {x : Nat → Nat} {m i : Nat}
    (hx : ∀ k, k < h.length → x (i+k) ≤ m) : Spec.dot h x i ≤ h.sum * m := by
  induction h generalizing i with
  | nil => exact Nat.zero_le _
  | cons c h ih =>
    have a := hx 0 (by simp)
    have b := ih (i := i+1) (fun k hk => by
      have := hx (k+1) (by simp; omega)
      rwa [show i + 1 + k = i + (k+1) by omega])
    rw [Spec.dot, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left c a) b

/-- Output `n` of a FIR filter over region `j`. -/
def firV (cap : Caps) (j : Nat) (h : List Nat) (k n : Nat) : V := shrV cap (dotV cap j h n) k

theorem firV_ok {C : Shape} {ρ : Env} {s : State} (pl : Placed C ρ s.memory) {j : Nat}
    (h : List Nat) (k n m : Nat) (hc : ∀ c ∈ h, c < 4294967296)
    (hs : 2*(n + h.length) ≤ (C.at j).size)
    (hx : ∀ i, i < h.length → half s (ρ.base j) (n+i) ≤ m) (small : h.sum * m < 4294967296) :
    (firV C.cap j h k n).Holds ρ (Spec.fir h k (half s (ρ.base j)) n) := by
  have a := shrV_ok pl.ok (dotV_ok pl h n hc hs) k
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (dot_le hx) small)] at a
  exact a

/-- Upper bound for the bytes of unsigned 12-bit samples in halfwords. -/
def cap12 (o : Nat) : Nat := if Nat.beq (o % 2) 1 then 15 else 255

theorem cap12_ok {s : State} {p n : Nat} (h : ∀ i, i < n → half s p i < 4096) (o : Nat)
    (ho : o < 2*n) : byteAt s.memory (p + o) ≤ cap12 o := by
  have q := h (o/2) (by omega)
  have z := byteAt_lt s.memory (p + o)
  unfold cap12 half at *
  split
  next e =>
    rw [Nat.beq_eq] at e
    rw [show p + (2*(o/2) + 1) = p + o by omega] at q
    omega
  · omega

/-- The stack pointer as the end of region `j`. -/
def spE (j : Nat) : E := .cons 1 (.base j) (.cons stackBudget .one .nil)
def ptrE (j : Nat) : E := .cons 1 (.base j) .nil

end VerifiedOpt
