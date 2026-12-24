import Lean
import VerifiedOpt.Kernels.Mean2
import VerifiedOpt.Kernels.Mean16
import VerifiedOpt.Kernels.Fir5
import VerifiedOpt.Kernels.FirnBinomial

/-! Negative controls and non-vacuity.

The contracts must reject code that jumps to a fixed address, must be
satisfiable by a real state, and the checker must reject wrong programs. -/
open Machine.RiscV RV2Lean VerifiedOpt
namespace Controls

/-! ## The gap of rv2lean issue 20 -/

/-- `mv ra, a1; ret` returns to the address in `a1` instead of the caller. -/
def hijack : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [ (0x93, 0x80, 0x05, 0x00), (0x67, 0x80, 0x00, 0x00) ]

/-- `jr t1`: with `t1 = 0` this reaches the stop address used by `RV2Lean.Correct`. -/
def nullCall : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [ (0x67, 0x00, 0x03, 0x00) ]

/-- A machine state with 4096 zero bytes of RAM and the stack at its end. -/
def witness (rom : Image) (ra a0 a1 : Nat) : State where
  pc := rom.entry
  regs r := if r = 1 then ra else if r = 2 then 4096 else if r = 10 then a0
    else if r = 11 then a1 else 0
  memory := List.replicate 4096 0

theorem witness_called (rom : Image) (ra a0 a1 : Nat) (al : ra % 4 = 0) (lt : ra < 4294967296)
    (out : Outside rom ra) : Called rom ra (witness rom ra a0 a1) :=
  ⟨rfl, rfl, Nat.mod_eq_of_lt lt, al, out⟩

theorem witness_stack (rom : Image) (ra a0 a1 : Nat) : Stack (witness rom ra a0 a1) 4096 :=
  ⟨rfl, rfl, by decide, by rw [witness, List.length_replicate]; decide⟩

/-- A program that reaches one address cannot meet a contract for all callers. -/
theorem fixed_target_rejected (rom : Image) (out4 : Outside rom 4)
    (stuck : ∀ t, ¬ Returns rom 4 (witness rom 4 0 0) t) (steps : Nat) :
    ¬ Mean2.Implements rom steps := by
  intro h
  obtain ⟨t, _, _, r, _⟩ := h (witness rom 4 0 0) 4 4096 0 0
    (witness_called rom 4 0 0 rfl (by decide) out4) (witness_stack ..) rfl rfl
  exact stuck t r.returns

theorem hijack_rejected (steps : Nat) : ¬ Mean2.Implements hijack steps := by
  apply fixed_target_rejected _ (.inl (by decide))
  intro t r
  cases r with
  | here _ _ h => exact absurd h (by decide)
  | step _ _ e r =>
    cases e
    cases r with
    | here _ _ h => exact absurd h (by decide)
    | step _ _ e r =>
      cases e
      cases r with
      | here _ _ h => exact absurd h (by decide)
      | step _ _ e _ => cases e

theorem nullCall_rejected (steps : Nat) : ¬ Mean2.Implements nullCall steps := by
  apply fixed_target_rejected _ (.inl (by decide))
  intro t r
  cases r with
  | here _ _ h => exact absurd h (by decide)
  | step _ _ e r =>
    cases e
    cases r with
    | here _ _ h => exact absurd h (by decide)
    | step _ _ e _ => cases e

/-! ## The preconditions are inhabited -/

theorem half_zero (rom : Image) (ra a0 a1 p i : Nat) : half (witness rom ra a0 a1) p i < 4096 := by
  have z : ∀ i, byteAt (List.replicate 4096 (0 : Byte)) i = 0 := by
    intro i
    unfold byteAt
    rw [List.getElem?_replicate]
    split <;> rfl
  unfold half witness
  simp only [z]
  decide

theorem fir5_inhabited (rom : Image) (out : Outside rom 4) :
    ∃ s ra sp x y, Called rom ra s ∧ Stack s sp ∧
      Machine.RiscV.read s 10 = x ∧ Machine.RiscV.read s 11 = y ∧
      Buffer s x 40 ∧ Buffer s y 32 ∧ Apart x 40 y 32 ∧
      Apart x 40 (sp - stackBudget) stackBudget ∧ Apart y 32 (sp - stackBudget) stackBudget ∧
      ∀ i, i < 20 → half s x i < 4096 := by
  have len : (witness rom 4 256 512).memory.length = 4096 := List.length_replicate
  exact ⟨witness rom 4 256 512, 4, 4096, 256, 512, witness_called _ _ _ _ rfl (by decide) out,
    witness_stack .., rfl, rfl, ⟨rfl, by rw [len]; decide, by decide⟩,
    ⟨rfl, by rw [len]; decide, by decide⟩, .inl (by decide), .inl (by decide), .inl (by decide),
    fun i _ => half_zero ..⟩

theorem mean16_inhabited (rom : Image) (out : Outside rom 4) :
    ∃ s ra sp x, Called rom ra s ∧ Stack s sp ∧ Machine.RiscV.read s 10 = x ∧ Buffer s x 32 ∧
      Apart x 32 (sp - stackBudget) stackBudget ∧ ∀ i, i < 16 → half s x i < 4096 := by
  have len : (witness rom 4 256 512).memory.length = 4096 := List.length_replicate
  exact ⟨witness rom 4 256 512, 4, 4096, 256, witness_called _ _ _ _ rfl (by decide) out,
    witness_stack .., rfl, ⟨rfl, by rw [len]; decide, by decide⟩, .inl (by decide),
    fun i _ => half_zero ..⟩

theorem firn_inhabited (rom : Image) (out : Outside rom 4) :
    ∃ s, FirN.Pre FirnBinomial.params rom s 4 256 512 8 := by
  let s : State := { witness rom 4 256 512 with regs := fun r =>
    if r = 12 then 8 else (witness rom 4 256 512).regs r }
  have len : s.memory.length = 4096 := List.length_replicate
  refine ⟨s, ⟨rfl, rfl, rfl, rfl, out⟩, rfl, rfl, rfl, by decide, rfl,
    ⟨rfl, by rw [len]; decide, by decide⟩, ⟨rfl, by rw [len]; decide, by decide⟩,
    .inl (by decide), fun i _ => half_zero rom 4 256 512 256 i⟩

/-! ## Values of the specifications -/

example : Spec.mean2 0xffffffff 0xffffffff = 0xffffffff := by decide
example : Spec.mean2 3 4 = 3 := by decide
example : Spec.fir [1,4,6,4,1] 4 (fun i => if i = 2 then 16 else 0) 0 = 6 := by decide
example : Spec.fir [1,4,6,4,1] 4 (fun i => i * i) 3 = 26 := by decide
example : Spec.mean16 (fun i => i) = 7 := by decide

open Lean in
run_meta do
  for name in [``accepts_ok, ``Mean2.prove, ``Mean16.prove, ``Fir.prove, ``FirN.prove, ``hijack_rejected,
      ``nullCall_rejected, ``fir5_inhabited, ``mean16_inhabited, ``firn_inhabited] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms in {name}: {axs}"

end Controls
