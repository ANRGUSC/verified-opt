import VerifiedOpt.Memory

/-! A symbolic RV32IM executor, proved against `Machine.RiscV.exec`.

`step` never guesses. It returns `none` for an unsupported instruction, an
address outside the declared regions, a misaligned access or a branch that it
cannot decide. `run_ok` turns a successful run into machine execution. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt

structure Sym where
  pc : Nat
  regs : List V
  log : List Wr

def Sym.get (σ : Sym) (r : Reg) : V :=
  if Nat.beq r.val 0 then const 0 else σ.regs.getD r.val (const 0)

def setK {β : Type} : List V → Nat → V → (List V → β) → β
  | [], _, _, k => k []
  | _ :: t, 0, v, k => k (v :: t)
  | x :: t, n+1, v, k => setK t n v fun t => k (x :: t)

theorem setK_eq {β : Type} (l : List V) (n : Nat) (v : V) (k : List V → β) :
    setK l n v k = k (l.set n v) := by
  induction l generalizing n k with
  | nil => rfl
  | cons x t ih =>
    cases n with
    | zero => rfl
    | succ n => rw [setK, ih]; rfl

/-- Write a register and advance. All parts are evaluated before storing. -/
def Sym.write (σ : Sym) (d : Reg) (v : V) : Option Sym :=
  forceNat (σ.pc + 4) fun pc =>
  if Nat.beq d.val 0 then some ⟨pc, σ.regs, σ.log⟩ else
  match v with
  | ⟨p, hi⟩ => forceNat hi fun hi => setK σ.regs d.val ⟨p, hi⟩ fun regs => some ⟨pc, regs, σ.log⟩

def Sym.goto (σ : Sym) (t : Nat) : Option Sym :=
  if Nat.beq (t % 4) 0 then forceNat t fun t => some ⟨t, σ.regs, σ.log⟩ else none

def Sym.branch (σ : Sym) (c : Option Bool) (d : Int) : Option Sym :=
  match c with
  | none => none
  | some true => σ.goto (unsigned (Int.ofNat σ.pc + d))
  | some false => forceNat (σ.pc + 4) fun pc => some ⟨pc, σ.regs, σ.log⟩

def flip : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

/-- An address of the form `base j + off`. -/
def resolve : E → Option (Nat × Nat)
  | .cons c (.base j) .nil => if Nat.beq c 1 then some (j, 0) else none
  | .cons c (.base j) (.cons o .one .nil) => if Nat.beq c 1 then some (j, o) else none
  | _ => none

def access (C : Shape) (j off w : Nat) : Bool :=
  Nat.ble (off + w) (C.at j).size && (Nat.beq (off % w) 0 && Nat.beq ((C.at j).align % w) 0)

def Sym.load (C : Shape) (σ : Sym) (rd r : Reg) (d : Int) (w : Nat) (sg : Bool) : Option Sym :=
  match resolve (addV C.cap (σ.get r) (const (unsigned d))).p with
  | none => none
  | some (j, off) =>
    if access C j off w then
      match lookup C.cap j off w σ.log with
      | none => none
      | some v => if sg && !Nat.blt v.hi (2^(8*w-1)) then none else σ.write rd v
    else none

def Sym.store (C : Shape) (σ : Sym) (r x : Reg) (d : Int) (w : Nat) : Option Sym :=
  match resolve (addV C.cap (σ.get r) (const (unsigned d))).p with
  | none => none
  | some (j, off) =>
    if access C j off w && (C.at j).writable then
      forceNat (σ.pc + 4) fun pc => forceNat j fun j => forceNat off fun off =>
      match σ.get x with
      | ⟨p, hi⟩ => some ⟨pc, σ.regs, ⟨j, off, w, ⟨p, hi⟩⟩ :: σ.log⟩
    else none

/-- Arithmetic right shift of a word that is known to be nonnegative. -/
def Sym.sra (cap : Caps) (σ : Sym) (rd r : Reg) (k : Nat) : Option Sym :=
  if Nat.blt (σ.get r).hi 2147483648 then σ.write rd (shrV cap (σ.get r) k) else none

def step (C : Shape) (i : Instr) (σ : Sym) : Option Sym :=
  let cap := C.cap
  match i with
  | .lui rd x => σ.write rd (const (x * 4096 % 4294967296))
  | .auipc rd x => σ.write rd (const ((σ.pc + x * 4096) % 4294967296))
  | .jal rd d => if Nat.beq rd.val 0 then σ.goto (unsigned (Int.ofNat σ.pc + d)) else none
  | .beq a b d => σ.branch (eqV cap (σ.get a) (σ.get b)) d
  | .bne a b d => σ.branch (flip (eqV cap (σ.get a) (σ.get b))) d
  | .bltu a b d => σ.branch (ltuB (σ.get a) (σ.get b)) d
  | .bgeu a b d => σ.branch (flip (ltuB (σ.get a) (σ.get b))) d
  | .blt a b d => σ.branch (ltsB (σ.get a) (σ.get b)) d
  | .bge a b d => σ.branch (flip (ltsB (σ.get a) (σ.get b))) d
  | .lb rd r d => σ.load C rd r d 1 true
  | .lh rd r d => σ.load C rd r d 2 true
  | .lw rd r d => σ.load C rd r d 4 false
  | .lbu rd r d => σ.load C rd r d 1 false
  | .lhu rd r d => σ.load C rd r d 2 false
  | .sb r x d => σ.store C r x d 1
  | .sh r x d => σ.store C r x d 2
  | .sw r x d => σ.store C r x d 4
  | .addi rd r x => σ.write rd (addV cap (σ.get r) (const (unsigned x)))
  | .xori rd r x => σ.write rd (xorV cap (σ.get r) (const (unsigned x)))
  | .ori rd r x => σ.write rd (orV cap (σ.get r) (const (unsigned x)))
  | .andi rd r x => σ.write rd (andV cap (σ.get r) (const (unsigned x)))
  | .sltiu rd r x => σ.write rd (ltuV cap (σ.get r) (const (unsigned x)))
  | .slli rd r k => σ.write rd (shlV cap (σ.get r) k)
  | .srli rd r k => σ.write rd (shrV cap (σ.get r) k)
  | .srai rd r k => σ.sra cap rd r k
  | .add rd a b => σ.write rd (addV cap (σ.get a) (σ.get b))
  | .sub rd a b => σ.write rd (subV cap (σ.get a) (σ.get b))
  | .and rd a b => σ.write rd (andV cap (σ.get a) (σ.get b))
  | .or rd a b => σ.write rd (orV cap (σ.get a) (σ.get b))
  | .xor rd a b => σ.write rd (xorV cap (σ.get a) (σ.get b))
  | .sltu rd a b => σ.write rd (ltuV cap (σ.get a) (σ.get b))
  | .mul rd a b => σ.write rd (mulV cap (σ.get a) (σ.get b))
  | _ => none

/-! ## Soundness -/

/-- Memory events that a program may add to the trace. -/
def Allowed (C : Shape) (base : Nat → Nat) : Event → Prop
  | .load a n => 0 < n ∧ a % n = 0 ∧ ∃ j, base j ≤ a ∧ a + n ≤ base j + (C.at j).size
  | .store a n _ => 0 < n ∧ a % n = 0 ∧ ∃ j, (C.at j).writable = true ∧
      base j ≤ a ∧ a + n ≤ base j + (C.at j).size
  | .fence .. => False

structure Rel (C : Shape) (ρ : Env) (s₀ : State) (σ : Sym) (s : State) : Prop where
  live : (s.halted || s.trap.isSome) = false
  pc : s.pc = σ.pc
  len : σ.regs.length = 32
  regs : ∀ r, (σ.get r).Holds ρ (Machine.RiscV.read s r)
  log : ∀ e ∈ σ.log, e.Ok C ρ
  memory : s.memory = replay ρ σ.log s₀.memory
  events : ∃ new, s.events = s₀.events ++ new ∧ ∀ e ∈ new, Allowed C ρ.base e

theorem read_write (s : State) (d r : Reg) (v : Nat) :
    Machine.RiscV.read (Machine.RiscV.write s d v) r =
      if r = d ∧ d ≠ 0 then mask v else Machine.RiscV.read s r := by
  unfold Machine.RiscV.read Machine.RiscV.write
  by_cases hd : d = 0
  · simp [hd]
  · by_cases hr : r = d
    · subst hr; simp [hd, mask_mask]
    · by_cases h0 : r = 0
      · subst h0; simp [hd, hr]
      · simp [hd, hr, h0]

theorem get_write {σ σ' : Sym} {d : Reg} {v : V} (e : σ.write d v = some σ')
    (len : σ.regs.length = 32) :
    σ'.pc = σ.pc + 4 ∧ σ'.log = σ.log ∧ σ'.regs.length = 32 ∧
    ∀ r, σ'.get r = if r = d ∧ d ≠ 0 then v else σ.get r := by
  obtain ⟨p, hi⟩ := v
  simp only [Sym.write, forceNat_eq, setK_eq] at e
  split at e
  next z =>
    rw [Nat.beq_eq] at z
    have : d = 0 := Fin.ext z
    cases e
    exact ⟨rfl, rfl, len, fun r => by simp [this, Sym.get]⟩
  next z =>
    rw [Nat.beq_eq] at z
    have hd : d ≠ 0 := fun h => z (congrArg Fin.val h)
    cases e
    refine ⟨rfl, rfl, by simpa using len, fun r => ?_⟩
    unfold Sym.get
    by_cases hr : r = d
    · subst hr
      have a : Nat.beq r.val 0 = false := by
        apply Bool.eq_false_iff.mpr; rw [ne_eq, Nat.beq_eq]; exact z
      simp [a, hd, len]
    · have ne : d.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hr, ne]

section
variable {C : Shape} {ρ : Env} {s₀ s : State} {σ σ' : Sym}

theorem next_pc (h : s.pc = σ.pc) (lt : σ.pc + 4 < 4294967296) :
    mask (s.pc + 4) = σ.pc + 4 := by
  rw [h]; exact Nat.mod_eq_of_lt lt

theorem Rel.write (h : Rel C ρ s₀ σ s) (lt : σ.pc + 4 < 4294967296) {d : Reg} {v : V} {x : Nat}
    (hv : v.Holds ρ (mask x)) (e : σ.write d v = some σ') :
    Rel C ρ s₀ σ' (next (Machine.RiscV.write s d x)) := by
  obtain ⟨e1, e2, e3, e4⟩ := get_write e h.len
  have hw : ∀ (P : State → Prop), P s → P {s with regs := fun r => if r = d then mask x else s.regs r}
      → P (Machine.RiscV.write s d x) := by
    intro P a b; unfold Machine.RiscV.write; split <;> assumption
  refine ⟨hw (fun s => (s.halted || s.trap.isSome) = false) h.live h.live, ?_, e3, ?_, by rw [e2]; exact h.log, ?_, ?_⟩
  · rw [e1]
    exact hw (fun s => mask (s.pc + 4) = σ.pc + 4) (next_pc h.pc lt) (next_pc h.pc lt)
  · intro r
    rw [e4]
    change V.Holds ρ _ (Machine.RiscV.read (Machine.RiscV.write s d x) r)
    rw [read_write]
    split
    · exact hv
    · exact h.regs r
  · rw [e2]
    exact hw (fun s => s.memory = replay ρ σ.log s₀.memory) h.memory h.memory
  · exact hw (fun s => ∃ new, s.events = s₀.events ++ new ∧ ∀ e ∈ new, Allowed C ρ.base e) h.events h.events

theorem Rel.goto (h : Rel C ρ s₀ σ s) {t : Nat} (e : σ.goto t = some σ') :
    t % 4 = 0 ∧ Rel C ρ s₀ σ' {s with pc := t} := by
  simp only [Sym.goto, forceNat_eq] at e
  split at e
  next z =>
    rw [Nat.beq_eq] at z
    cases e
    exact ⟨z, h.live, rfl, h.len, h.regs, h.log, h.memory, h.events⟩
  · contradiction

theorem Rel.branch (h : Rel C ρ s₀ σ s) (lt : σ.pc + 4 < 4294967296) {c : Option Bool} {d : Int}
    {P : Prop} [Decidable P] (hc : ∀ t, c = some t → (P ↔ t = true))
    (e : σ.branch c d = some σ') :
    Rel C ρ s₀ σ' (if P then branchOrTrap s d else next s) := by
  unfold Sym.branch at e
  split at e
  · contradiction
  · rw [ite_eq_left ((hc _ rfl).mpr rfl)]
    obtain ⟨z, r⟩ := h.goto e
    unfold branchOrTrap
    rw [h.pc]
    simp only [z, ↓reduceIte]
    exact r
  · have n : ¬ P := fun p => by have := (hc _ rfl).mp p; contradiction
    rw [ite_eq_right n]
    simp only [forceNat_eq] at e
    cases e
    exact ⟨h.live, next_pc h.pc lt, h.len, h.regs, h.log, h.memory, h.events⟩

theorem flip_ok {c : Option Bool} {P : Prop} [Decidable P] (hc : ∀ t, c = some t → (P ↔ t = true)) :
    ∀ t, flip c = some t → (¬ P ↔ t = true) := by
  intro t h
  cases c with
  | none => contradiction
  | some b =>
    have := hc b rfl
    simp only [flip, Option.some.injEq] at h
    subst h
    rw [this]; cases b <;> simp

theorem imm_ok (x : Nat) (d : Int) (hx : x < 4294967296) :
    unsigned (signed32 x + d) = (x + unsigned d) % 4294967296 := by
  unfold unsigned signed32 sext modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

theorem unsigned_lt (d : Int) : unsigned d < 4294967296 := by
  unfold unsigned modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  omega

theorem mask_lit (x : Nat) : mask x = x % 4294967296 := rfl

theorem mask_small {x : Nat} (h : x < 4294967296) : mask x = x := Nat.mod_eq_of_lt h

theorem resolve_ok {p : E} {j off : Nat} (h : resolve p = some (j, off)) :
    p.val ρ = ρ.base j + off := by
  unfold resolve at h
  split at h
  · split at h
    next z => rw [Nat.beq_eq] at z; cases h; subst z; simp [E.val]
    · contradiction
  · split at h
    next z => rw [Nat.beq_eq] at z; cases h; subst z; simp [E.val]
    · contradiction
  · contradiction

theorem addr_ok (pl : Placed C ρ s₀.memory) (h : Rel C ρ s₀ σ s) (r : Reg) (d : Int) {j off w : Nat}
    (e : resolve (addV C.cap (σ.get r) (const (unsigned d))).p = some (j, off))
    (hw : 0 < w) (fits : off + w ≤ (C.at j).size) :
    addr s r d = ρ.base j + off := by
  have a := (addV_ok pl.ok (h.regs r) (const_ok (unsigned_lt d))).1
  have b := pl.below j
  rw [resolve_ok e] at a
  unfold addr
  rw [imm_ok _ _ (h.regs r).lt, a, Nat.mod_eq_of_lt (by omega)]

theorem width_ok {w b off al : Nat} (hb : b % al = 0) (ho : off % w = 0) (ha : al % w = 0) :
    (b + off) % w = 0 := by
  have d1 : al ∣ b := Nat.dvd_of_mod_eq_zero hb
  have d2 : w ∣ al := Nat.dvd_of_mod_eq_zero ha
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans d2 d1) (Nat.dvd_of_mod_eq_zero ho))

theorem Rel.load (pl : Placed C ρ s₀.memory) (h : Rel C ρ s₀ σ s) (lt : σ.pc + 4 < 4294967296)
    {rd r : Reg} {d : Int} {w : Nat} {sg : Bool} (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (ext : Nat → Nat) (hext : ∀ x, x < 256^w → (sg = true → x < 2^(8*w-1)) → mask (ext x) = x)
    (e : σ.load C rd r d w sg = some σ') :
    ∃ s', loadResult s (addr s r d) w
        (fun x => next (Machine.RiscV.write s rd (ext x))) = some s' ∧ Rel C ρ s₀ σ' s' := by
  unfold Sym.load at e
  split at e
  · contradiction
  next j off hr =>
    split at e
    next ha =>
      simp only [access, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ha
      split at e
      · contradiction
      next v hl =>
        split at e
        · contradiction
        next hs =>
          have wpos : 0 < w := by omega
          have hv := lookup_ok pl ha.1 σ.log h.log hl
          rw [← h.memory] at hv
          have adr := addr_ok pl h r d hr wpos ha.1
          have bb := pl.below j
          have bi := pl.inside j
          have fit : Stride.Fits s.memory.length w (ρ.base j + off) := by
            refine ⟨?_, show ρ.base j + off + w ≤ 4294967296 by omega⟩
            rw [h.memory, replay_length]; omega
          have small : Stride.fetch s.memory (ρ.base j + off) w < 256^w := by
            rw [fetch_bytes _ _ _ (by omega)]
            exact bytes_lt (fun i _ => byteAt_lt ..)
          have hx := hext _ small (by
            intro t
            subst t
            simp only [Bool.true_and, Bool.not_eq_true, Bool.not_eq_false', Nat.blt_eq] at hs
            exact Nat.lt_of_le_of_lt hv.2 hs)
          refine ⟨_, rfl, ?_⟩
          rw [adr, Stride.fetch_ok s _ _ _ rfl fit]
          have q := h.write lt (d := rd) (x := ext (Stride.fetch s.memory (ρ.base j + off) w))
            (by rw [hx]; exact hv) e
          obtain ⟨new, n1, n2⟩ := q.events
          refine ⟨q.live, q.pc, q.len, q.regs, q.log, q.memory, new ++ [.load (ρ.base j + off) w], ?_, ?_⟩
          · simp only [n1, List.append_assoc]
          · intro ev hev
            rw [List.mem_append, List.mem_singleton] at hev
            rcases hev with hev | rfl
            · exact n2 ev hev
            · exact ⟨wpos, width_ok (pl.aligned j) ha.2.1 ha.2.2, j, by omega, by omega⟩
    · contradiction

theorem Rel.store (pl : Placed C ρ s₀.memory) (h : Rel C ρ s₀ σ s) (lt : σ.pc + 4 < 4294967296)
    {r x : Reg} {d : Int} {w : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (e : σ.store C r x d w = some σ') :
    ∃ s', storeResult s (addr s r d) w (Machine.RiscV.read s x) = some s' ∧ Rel C ρ s₀ σ' s' := by
  unfold Sym.store at e
  split at e
  · contradiction
  next j off hr =>
    split at e
    next ha =>
      simp only [access, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ha
      obtain ⟨⟨h1, h2, h2'⟩, h3⟩ := ha
      have adr := addr_ok pl h r d hr (by omega) h1
      have bb := pl.below j
      have bi := pl.inside j
      have fit : Stride.Fits s.memory.length w (ρ.base j + off) := by
        refine ⟨?_, show ρ.base j + off + w ≤ 4294967296 by omega⟩
        rw [h.memory, replay_length]; omega
      have hx := h.regs x
      simp only [forceNat_eq] at e
      cases e
      refine ⟨_, rfl, ?_⟩
      rw [adr, Stride.put_ok (next s) s.memory _ _ _ rfl fit]
      obtain ⟨new, n1, n2⟩ := h.events
      refine ⟨h.live, next_pc h.pc lt, h.len, h.regs, ?_, ?_, new ++ [.store (ρ.base j + off) w (Machine.RiscV.read s x)], ?_, ?_⟩
      · intro ev hev
        rcases List.mem_cons.mp hev with rfl | hev
        · exact ⟨h1, h3, by rw [← hx.1]; exact hx⟩
        · exact h.log ev hev
      · change Stride.put s.memory (ρ.base j + off) w _ = Stride.put (replay ρ σ.log s₀.memory) (ρ.base j + off) w _
        rw [h.memory, ← hx.1]
      · change s.events ++ _ = _
        rw [n1, List.append_assoc]
      · intro ev hev
        rw [List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact n2 ev hev
        · exact ⟨by omega, width_ok (pl.aligned j) h2 h2', j, h3, by omega, by omega⟩
    · contradiction

theorem sext_small (n x : Nat) (h : x < 2^(n-1)) (hn : 0 < n) (h32 : n ≤ 32) :
    mask (unsigned (sext n x)) = x := by
  have p : 2^n = 2 * 2^(n-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have q : 2^n ≤ 2^32 := Nat.pow_le_pow_right (by decide) h32
  have r : (2:Nat)^32 = 4294967296 := rfl
  unfold sext
  rw [Nat.mod_eq_of_lt (show x < 2^n by omega)]
  simp only [h, ↓reduceIte]
  unfold unsigned mask modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  omega

end
end VerifiedOpt
