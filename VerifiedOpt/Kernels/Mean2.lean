import VerifiedOpt.Contract

/-! `mean2(a, b)`: the 33-bit mean of two unsigned words. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt.Mean2

/-- For every pair of words, every caller and every machine state with a stack,
the image returns the exact mean after at most `steps` instructions. -/
def Implements (rom : Image) (steps : Nat) : Prop :=
  ∀ (s : State) (ra sp a b : Nat), Called rom ra s → Stack s sp →
    Machine.RiscV.read s 10 = a → Machine.RiscV.read s 11 = b →
    ∃ t n, n ≤ steps ∧ ReturnsIn rom ra n s t ∧ Machine.RiscV.read t 10 = Spec.mean2 a b ∧
      Returned ra [] [(sp - stackBudget, stackBudget)] s t

def shape : Shape := [{ size := stackBudget, writable := true }]
def args (r : Nat) : Option E := if Nat.beq r 2 then some (spE 0) else none
def ab : E := E.addX (.cons 1 (.reg 10) .nil) (.cons 1 (.reg 11) .nil)
def expect : Expect := { result := some (E.shift shape.cap ab 1) }

theorem prove {rom : Image} {ops : List Instr} {fuel : Nat} (code : Code rom ops)
    (acc : accepts shape ops rom.base rom.entry fuel args expect = true) : Implements rom fuel := by
  intro s ra sp a b call st ha hb
  have splt : sp < 4294967296 := st.reg ▸ read_small s 2
  have room := st.room
  have top := st.top
  have al := st.aligned
  unfold stackBudget at room
  let B : Nat → Nat := fun j => match j with | 0 => sp - 256 | _ => 0
  have pl : Placed shape (envOf shape s B) s.memory := by
    apply placed_of
    · intro j; match j with
      | 0 => change sp - 256 < _; omega
      | j+1 => change 0 < _; decide
    · intro j; match j with
      | 0 => change sp - 256 + 256 ≤ _; omega
      | j+1 => exact Nat.zero_le _
    · intro j; match j with
      | 0 => change sp - 256 + 256 ≤ _; omega
      | j+1 => exact Nat.zero_le _
    · intro j; match j with
      | 0 => change (sp - 256) % 4 = 0; omega
      | j+1 => rfl
    · intro i j ne w; match i, j with
      | 0, 0 => exact absurd rfl ne
      | 0, j+1 => exact .inr (Nat.zero_le _)
      | i+1, _ => cases w
    · intro j o ho; match j with
      | 0 => exact Nat.le_of_lt_succ (byteAt_lt ..)
      | j+1 => cases ho
  have regs := envOf_reg shape s B
  obtain ⟨t, n, le, r, cl, res, _⟩ := accepts_ok code acc pl call regs (by
    intro r e he
    unfold args at he
    split at he
    next h =>
      rw [Nat.beq_eq] at h
      have : r = 2 := Fin.ext h
      subst this
      cases he
      refine ⟨by decide, ?_⟩
      rw [st.reg]
      change sp = (1 * (sp - 256) + (256 * 1 + 0)) % 4294967296
      omega
    · cases he)
  refine ⟨t, n, le, r, ?_, cl.returned ?_ ?_⟩
  · have ra' : (envOf shape s B).reg 10 = a := (regs 10).trans ha
    have rb' : (envOf shape s B).reg 11 = b := (regs 11).trans hb
    have la : a < 4294967296 := ha ▸ read_small s 10
    have lb : b < 4294967296 := hb ▸ read_small s 11
    have e : ab.val (envOf shape s B) = a + b := by
      unfold ab
      rw [E.val_addX]
      simp only [E.val, ra', rb', Nat.one_mul, Nat.add_zero]
    rw [res _ rfl, E.val_shift pl.ok, e, Spec.mean2, Nat.pow_one]
    exact Nat.mod_eq_of_lt (by omega)
  · intro j w; match j with
    | 0 => exact List.mem_singleton.mpr rfl
    | j+1 => cases w
  · intro j; match j with
    | 0 => exact .inr (List.mem_singleton.mpr rfl)
    | j+1 => exact .inl rfl

end VerifiedOpt.Mean2
