import VerifiedOpt.Contract

/-! Segments of a program and counted loops.

A loop is checked once, for a symbolic iteration. Regions become windows that
move by a fixed stride, and one extra atom counts the iterations that remain. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt

/-- Run until the program counter is `cut`. -/
def upto (C : Shape) (ops : List Instr) (b cut : Nat) : Nat → Sym → Option Sym
  | 0, σ => if Nat.beq σ.pc cut then some σ else none
  | n+1, σ =>
    if Nat.beq σ.pc cut then some σ else
    match fetchI ops b σ.pc with
    | none => none
    | some i =>
      match step C i σ with
      | none => none
      | some σ' => upto C ops b cut n σ'

/-- `s` reaches `t` after `k` instructions, whatever happens afterwards. -/
def Leads (rom : Image) (k : Nat) (s t : State) : Prop :=
  ∀ stop, Outside rom stop → ∀ m u, ReturnsIn rom stop m t u → ReturnsIn rom stop (m + k) s u

theorem Leads.trans {rom : Image} {i j : Nat} {s t u : State} (a : Leads rom i s t)
    (b : Leads rom j t u) : Leads rom (j + i) s u := by
  intro stop o m w r
  have q := a stop o _ _ (b stop o m w r)
  rwa [Nat.add_assoc] at q

theorem upto_ok {C : Shape} {ρ : Env} {s₀ : State} {rom : Image} {ops : List Instr}
    (code : Code rom ops) (pl : Placed C ρ s₀.memory) {cut : Nat} {σ' : Sym} :
    ∀ n (σ : Sym) (s : State), Rel C ρ s₀ σ s → upto C ops rom.base cut n σ = some σ' →
    ∃ s' k, k ≤ n ∧ Rel C ρ s₀ σ' s' ∧ σ'.pc = cut ∧ Leads rom k s s' := by
  intro n
  induction n with
  | zero =>
    intro σ s r h
    unfold upto at h
    split at h
    next e =>
      rw [Nat.beq_eq] at e
      cases h; exact ⟨s, 0, Nat.le_refl _, r, e, fun _ _ _ _ h => h⟩
    · contradiction
  | succ n ih =>
    intro σ s r h
    unfold upto at h
    split at h
    next e =>
      rw [Nat.beq_eq] at e
      cases h; exact ⟨s, 0, Nat.zero_le _, r, e, fun _ _ _ _ h => h⟩
    split at h
    · contradiction
    next i hf =>
      split at h
      · contradiction
      next τ hs =>
        rw [← r.pc] at hf
        obtain ⟨m, lt, out⟩ := fetchI_ok code hf
        rw [r.pc] at lt
        obtain ⟨t, he, rt⟩ := step_ok pl r lt hs
        obtain ⟨s', k, hk, r', e, go⟩ := ih τ t rt h
        exact ⟨s', k + 1, Nat.succ_le_succ hk, r', e, fun stop o j u q =>
          .step r.live (out stop o) (m.trans he) (go stop o j u q)⟩

/-! ## The iteration counter

`byte J 0` for a region of size zero is not a memory byte. It stands for the
number of iterations after the current one. -/

def countDown (C : Shape) (J : Nat) (e : E) : Bool :=
  match e with
  | .cons c (.byte j o) .nil => Nat.beq j J && (Nat.beq o 0 && (Nat.ble 1 c &&
      Nat.ble (c * C.cap J 0) 4294967295))
  | _ => false

theorem countDown_ok {C : Shape} {J : Nat} {e : E} (h : countDown C J e = true) :
    ∃ c, 1 ≤ c ∧ c * C.cap J 0 ≤ 4294967295 ∧ ∀ ρ, e.val ρ = c * ρ.byte J 0 := by
  unfold countDown at h
  split at h
  next c j o =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact ⟨c, h1, h2, fun ρ => by simp only [E.val, Nat.add_zero]⟩
  · contradiction

/-- `bne` back to `head`, taken exactly when iterations remain. -/
def backedge (C : Shape) (ops : List Instr) (b head J : Nat) (σ : Sym) : Bool :=
  match fetchI ops b σ.pc with
  | some (.bne x y d) =>
    Nat.beq (unsigned (Int.ofNat σ.pc + d)) head && (Nat.beq (head % 4) 0 &&
      (countDown C J ((σ.get x).p.add (neg (σ.get y).p)) ||
       countDown C J ((σ.get y).p.add (neg (σ.get x).p))))
  | _ => false

theorem count_ne {C : Shape} {ρ : Env} (ok : ρ.Ok C.cap) {J : Nat} {a b : V} {x y : Nat}
    (ha : a.Holds ρ x) (hb : b.Holds ρ y) (h : countDown C J (a.p.add (neg b.p)) = true) :
    x = y ↔ ρ.byte J 0 = 0 := by
  obtain ⟨c, c1, c2, v⟩ := countDown_ok h
  have e := E.val_add ρ a.p (neg b.p)
  have n := val_neg (ρ := ρ) b.p
  have := ha.1; have := hb.1
  have le := Nat.mul_le_mul_left c (ok.byte J 0)
  rw [v ρ] at e
  constructor
  · intro q
    have z : c * ρ.byte J 0 = 0 := by omega
    rcases Nat.mul_eq_zero.mp z with z | z
    · omega
    · exact z
  · intro z
    rw [z, Nat.mul_zero] at e
    omega

theorem backedge_ok {C : Shape} {ρ : Env} {s₀ s : State} {σ : Sym} {rom : Image} {ops : List Instr}
    (code : Code rom ops) (ok : ρ.Ok C.cap) (r : Rel C ρ s₀ σ s) {head J : Nat}
    (h : backedge C ops rom.base head J σ = true) :
    Leads rom 1 s {s with pc := if ρ.byte J 0 = 0 then σ.pc + 4 else head} := by
  unfold backedge at h
  split at h
  next x y d hf =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true] at h
    obtain ⟨tgt, al, cnt⟩ := h
    rw [← r.pc] at hf
    obtain ⟨m, lt, out⟩ := fetchI_ok code hf
    have dec : Machine.RiscV.read s x = Machine.RiscV.read s y ↔ ρ.byte J 0 = 0 := by
      rcases cnt with c | c
      · exact count_ne ok (r.regs x) (r.regs y) c
      · rw [← count_ne ok (r.regs y) (r.regs x) c]; exact ⟨Eq.symm, Eq.symm⟩
    have e : exec (.bne x y d) s = some {s with pc := if ρ.byte J 0 = 0 then σ.pc + 4 else head} := by
      change some (if Machine.RiscV.read s x ≠ Machine.RiscV.read s y then branchOrTrap s d
        else next s) = _
      by_cases z : ρ.byte J 0 = 0
      · have q := dec.mpr z
        rw [ite_eq_right (fun n => n q), ite_eq_left z]
        unfold next
        rw [next_pc r.pc (by rw [← r.pc]; exact lt)]
      · have q : Machine.RiscV.read s x ≠ Machine.RiscV.read s y := fun q => z (dec.mp q)
        rw [ite_eq_left q, ite_eq_right z]
        unfold branchOrTrap
        rw [r.pc, tgt]
        simp only [al, ↓reduceIte]
    intro stop o k u q
    exact .step r.live (out stop o) (m.trans e) q
  · contradiction

/-! ## Moving the windows

`advance` rewrites a value at the start of the next iteration in terms of the
atoms of the current one. It covers linear values only. -/

structure Strides where
  /-- bytes by which regions 0 and 1 move -/
  by_ : Nat
  /-- size of window 0 -/
  window : Nat

def Strides.atom (d : Strides) : E → Option E
  | .base j => if Nat.blt j 2 then some (.cons 1 (.base j) (.cons d.by_ .one .nil)) else none
  | .byte j o =>
    if Nat.beq j 0 && Nat.blt (o + d.by_) d.window then some (.cons 1 (.byte 0 (o + d.by_)) .nil)
    else if Nat.beq j 2 && Nat.beq o 0 then
      some (.cons 1 (.byte 2 0) (.cons 4294967295 .one .nil))
    else none
  | .one => some (.cons 1 .one .nil)
  | _ => none

def Strides.advance (d : Strides) : E → Option E
  | .nil => some .nil
  | .cons c a r =>
    match d.atom a, d.advance r with
    | some p, some q => some ((p.scale c).addX q)
    | _, _ => none
  | _ => none

/-- `ρ'` describes the iteration after `ρ`. -/
structure Next (d : Strides) (ρ ρ' : Env) : Prop where
  base : ∀ j, j < 2 → ρ'.base j = ρ.base j + d.by_
  byte : ∀ o, o + d.by_ < d.window → ρ'.byte 0 o = ρ.byte 0 (o + d.by_)
  count : ρ.byte 2 0 = ρ'.byte 2 0 + 1

theorem Strides.atom_ok {d : Strides} {ρ ρ' : Env} (n : Next d ρ ρ') {a p : E}
    (h : d.atom a = some p) : p.val ρ % 4294967296 = a.val ρ' % 4294967296 := by
  unfold Strides.atom at h
  split at h
  next j =>
    split at h
    next q => rw [Nat.blt_eq] at q; cases h; simp only [E.val, n.base j q]; omega
    · contradiction
  next j o =>
    split at h
    next q =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at q
      obtain ⟨rfl, q⟩ := q
      cases h; simp only [E.val, n.byte o q]; omega
    split at h
    next q =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at q
      obtain ⟨rfl, rfl⟩ := q
      cases h; simp only [E.val, n.count]; omega
    · contradiction
  · cases h; rfl
  · contradiction

theorem Strides.advance_ok {d : Strides} {ρ ρ' : Env} (n : Next d ρ ρ') {e r : E}
    (h : d.advance e = some r) : r.val ρ % 4294967296 = e.val ρ' % 4294967296 := by
  induction e generalizing r with
  | nil => cases h; rfl
  | cons c a t _ ih =>
    unfold Strides.advance at h
    split at h
    next p q hp hq =>
      cases h
      have a1 := Strides.atom_ok n hp
      have a2 := ih hq
      rw [E.val_addX, E.val_scale, E.val]
      rw [Nat.add_mod, a2, Nat.mul_mod, a1, ← Nat.mul_mod, ← Nat.add_mod]
    · contradiction
  | _ => contradiction

/-- Values that can be advanced do not mention registers. -/
theorem Strides.advance_free {d : Strides} {e r : E} (h : d.advance e = some r) {ρ ρ' : Env}
    (hb : ρ.base = ρ'.base) (hy : ρ.byte = ρ'.byte) : e.val ρ = e.val ρ' := by
  induction e generalizing r with
  | nil => rfl
  | cons c a t _ ih =>
    unfold Strides.advance at h
    split at h
    next p q hp hq =>
      have a1 : a.val ρ = a.val ρ' := by
        cases a <;> first | contradiction | simp only [E.val, hb, hy]
      rw [E.val, E.val, a1, ih hq]
    · contradiction
  | _ => contradiction

/-! ## Environments with a counter -/

def envL (C : Shape) (s : State) (B : Nat → Nat) (count : Nat) : Env :=
  { envOf C s B with
    byte := fun j o => if o < (C.at j).size then byteAt s.memory (B j + o)
      else if Nat.beq j 2 && Nat.beq o 0 then count else 0 }

theorem placedL {C : Shape} {s : State} {B : Nat → Nat} {count : Nat}
    (pl : Placed C (envOf C s B) s.memory) (le : count ≤ C.cap 2 0) :
    Placed C (envL C s B count) s.memory where
  ok := by
    refine ⟨pl.ok.reg, pl.ok.base, fun j o => ?_⟩
    simp only [envL]
    split
    next h => have := pl.ok.byte j o; simpa only [envOf, h, ↓reduceIte] using this
    split
    next h =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, h.2]; exact le
    · exact Nat.zero_le _
  inside := pl.inside
  below := pl.below
  aligned := pl.aligned
  apart := pl.apart
  init := by
    intro j o h
    simp only [envL, h, ↓reduceIte]
    rfl

theorem envL_count {C : Shape} {s : State} {B : Nat → Nat} {count : Nat}
    (z : (C.at 2).size = 0) : (envL C s B count).byte 2 0 = count := by
  simp only [envL, z, Nat.lt_irrefl, ↓reduceIte]
  rfl

end VerifiedOpt
