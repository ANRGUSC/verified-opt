import VerifiedOpt.Contract

/-! `mean16(x)`: mean of 16 unsigned 12-bit samples stored in halfwords. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt.Mean16

/-- Calling convention: a0 = x, result in a0. The buffer is word aligned, does
not overlap the free stack, and every sample is below 4096. The function returns
after at most `steps` instructions. -/
def Implements (rom : Image) (steps : Nat) : Prop :=
  ∀ (s : State) (ra sp x : Nat), Called rom ra s → Stack s sp →
    Machine.RiscV.read s 10 = x → Buffer s x 32 →
    Apart x 32 (sp - stackBudget) stackBudget → (∀ i, i < 16 → half s x i < 4096) →
    ∃ t n, n ≤ steps ∧ ReturnsIn rom ra n s t ∧ Machine.RiscV.read t 10 = Spec.mean16 (half s x) ∧
      Returned ra [(x, 32)] [(sp - stackBudget, stackBudget)] s t

def shape : Shape :=
  [{ size := 32, cap := cap12 }, { size := stackBudget, writable := true }]

def args (r : Nat) : Option E :=
  if Nat.beq r 10 then some (ptrE 0) else if Nat.beq r 2 then some (spE 1) else none

def weights : List Nat := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def expect : Expect := { result := some (firV shape.cap 0 weights 4 0).p }

theorem prove {rom : Image} {ops : List Instr} {fuel : Nat} (code : Code rom ops)
    (acc : accepts shape ops rom.base rom.entry fuel args expect = true) : Implements rom fuel := by
  intro s ra sp x call st hx bx axs hs
  have splt : sp < 4294967296 := st.reg ▸ read_small s 2
  have xlt : x < 4294967296 := hx ▸ read_small s 10
  have room := st.room
  have top := st.top
  have al := st.aligned
  unfold stackBudget at room
  unfold Apart stackBudget at axs
  let B : Nat → Nat := fun j => match j with | 0 => x | 1 => sp - 256 | _ => 0
  have pl : Placed shape (envOf shape s B) s.memory := by
    apply placed_of
    · intro j; match j with
      | 0 => exact xlt
      | 1 => change sp - 256 < _; omega
      | j+2 => change 0 < _; decide
    · intro j; match j with
      | 0 => exact bx.inside
      | 1 => change sp - 256 + 256 ≤ _; omega
      | j+2 => exact Nat.zero_le _
    · intro j; match j with
      | 0 => exact bx.nowrap
      | 1 => change sp - 256 + 256 ≤ _; omega
      | j+2 => exact Nat.zero_le _
    · intro j; match j with
      | 0 => exact bx.aligned
      | 1 => change (sp - 256) % 4 = 0; omega
      | j+2 => rfl
    · intro i j ne w; match i, j with
      | 0, _ => cases w
      | 1, 0 => exact axs.symm
      | 1, 1 => exact absurd rfl ne
      | 1, j+2 => exact .inr (Nat.zero_le _)
      | i+2, _ => cases w
    · intro j o ho; match j with
      | 0 => exact cap12_ok hs o ho
      | 1 => exact Nat.le_of_lt_succ (byteAt_lt ..)
      | j+2 => cases ho
  have regs := envOf_reg shape s B
  obtain ⟨t, n, le, r, cl, res, _⟩ := accepts_ok code acc pl call regs (by
    intro r e he
    unfold args at he
    split at he
    next h =>
      rw [Nat.beq_eq] at h
      have : r = 10 := Fin.ext h
      subst this; cases he
      refine ⟨by decide, ?_⟩
      rw [hx]
      change x = (1 * x + 0) % 4294967296
      omega
    split at he
    next h =>
      rw [Nat.beq_eq] at h
      have : r = 2 := Fin.ext h
      subst this; cases he
      refine ⟨by decide, ?_⟩
      rw [st.reg]
      change sp = (1 * (sp - 256) + (256 * 1 + 0)) % 4294967296
      omega
    · cases he)
  refine ⟨t, n, le, r, ?_, cl.returned ?_ ?_⟩
  · have v := firV_ok (C := shape) (s := s) (B := B) pl.ok (j := 0) weights 4 0 4095
      (by decide) (by decide)
      (fun i hi => by rw [Nat.zero_add]; exact Nat.le_of_lt_succ (hs i hi)) (by decide)
    rw [res _ rfl, ← v.1]
    rfl
  · intro j w; match j with
    | 0 => cases w
    | 1 => exact List.mem_singleton.mpr rfl
    | j+2 => cases w
  · intro j; match j with
    | 0 => exact .inr (List.mem_cons_self ..)
    | 1 => exact .inr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    | j+2 => exact .inl rfl

end VerifiedOpt.Mean16
