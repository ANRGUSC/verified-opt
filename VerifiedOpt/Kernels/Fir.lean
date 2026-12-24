import VerifiedOpt.Contract

/-! A block FIR filter: `y[n] = (h[0]*x[n] + h[1]*x[n+1] + ...) >> k` for
`n < N`, on 12-bit samples stored in halfwords. The proof is generic in the
coefficients, the shift and the block length. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt.Fir

structure Params where
  h : List Nat
  k : Nat
  N : Nat

def Params.inputs (c : Params) : Nat := c.N + c.h.length - 1

/-- Calling convention: a0 = x, a1 = y. Both buffers are word aligned, do not
overlap each other or the free stack, and every input is below 4096. -/
def Implements (c : Params) (rom : Image) : Prop :=
  ∀ (s : State) (ra sp x y : Nat), Called rom ra s → Stack s sp →
    Machine.RiscV.read s 10 = x → Machine.RiscV.read s 11 = y →
    Buffer s x (2 * c.inputs) → Buffer s y (2 * c.N) →
    Apart x (2 * c.inputs) y (2 * c.N) →
    Apart x (2 * c.inputs) (sp - stackBudget) stackBudget →
    Apart y (2 * c.N) (sp - stackBudget) stackBudget →
    (∀ i, i < c.inputs → half s x i < 4096) →
    ∃ t, Returns rom ra s t ∧
      (∀ n, n < c.N → half t y n = Spec.fir c.h c.k (half s x) n) ∧
      Returned ra [(x, 2 * c.inputs)] [(y, 2 * c.N), (sp - stackBudget, stackBudget)] s t

def shape (c : Params) : Shape :=
  [{ size := 2 * c.inputs, cap := cap12 }, { size := 2 * c.N, writable := true },
   { size := stackBudget, writable := true }]

def args (r : Nat) : Option E :=
  if Nat.beq r 10 then some (ptrE 0) else if Nat.beq r 11 then some (ptrE 1)
  else if Nat.beq r 2 then some (spE 2) else none

def expect (c : Params) : Expect :=
  { outs := (List.range c.N).map fun n => (1, 2*n, 2, (firV (shape c).cap 0 c.h c.k n).p) }

/-- No 32-bit overflow in the specification itself. -/
def Params.small (c : Params) : Bool :=
  decide (c.h.sum * 4095 < 4294967296) && c.h.all (fun x => decide (x < 4294967296))

theorem prove {c : Params} {rom : Image} {ops : List Instr} {fuel : Nat} (code : Code rom ops)
    (small : c.small = true)
    (acc : accepts (shape c) ops rom.base rom.entry fuel args (expect c) = true) :
    Implements c rom := by
  intro s ra sp x y call st hx hy bx bY axy axs ays hs
  simp only [Params.small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at small
  have splt : sp < 4294967296 := st.reg ▸ read_small s 2
  have xlt : x < 4294967296 := hx ▸ read_small s 10
  have ylt : y < 4294967296 := hy ▸ read_small s 11
  have room := st.room
  have top := st.top
  have al := st.aligned
  unfold stackBudget at room
  unfold Apart stackBudget at axs ays
  unfold Apart at axy
  let B : Nat → Nat := fun j => match j with | 0 => x | 1 => y | 2 => sp - 256 | _ => 0
  have pl : Placed (shape c) (envOf (shape c) s B) s.memory := by
    apply placed_of
    · intro j; match j with
      | 0 => exact xlt
      | 1 => exact ylt
      | 2 => change sp - 256 < _; omega
      | j+3 => change 0 < _; decide
    · intro j; match j with
      | 0 => exact bx.inside
      | 1 => exact bY.inside
      | 2 => change sp - 256 + 256 ≤ _; omega
      | j+3 => exact Nat.zero_le _
    · intro j; match j with
      | 0 => exact bx.nowrap
      | 1 => exact bY.nowrap
      | 2 => change sp - 256 + 256 ≤ _; omega
      | j+3 => exact Nat.zero_le _
    · intro j; match j with
      | 0 => exact bx.aligned
      | 1 => exact bY.aligned
      | 2 => change (sp - 256) % 4 = 0; omega
      | j+3 => rfl
    · intro i j ne w; match i, j with
      | 0, _ => cases w
      | 1, 0 => exact axy.symm
      | 1, 1 => exact absurd rfl ne
      | 1, 2 => exact ays
      | 1, j+3 => exact .inr (Nat.zero_le _)
      | 2, 0 => exact axs.symm
      | 2, 1 => exact ays.symm
      | 2, 2 => exact absurd rfl ne
      | 2, j+3 => exact .inr (Nat.zero_le _)
      | i+3, _ => cases w
    · intro j o ho; match j with
      | 0 => exact cap12_ok hs o ho
      | 1 => exact Nat.le_of_lt_succ (byteAt_lt ..)
      | 2 => exact Nat.le_of_lt_succ (byteAt_lt ..)
      | j+3 => cases ho
  have regs := envOf_reg (shape c) s B
  obtain ⟨t, r, cl, _, outs⟩ := accepts_ok code acc pl call regs (by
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
      have : r = 11 := Fin.ext h
      subst this; cases he
      refine ⟨by decide, ?_⟩
      rw [hy]
      change y = (1 * y + 0) % 4294967296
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
  refine ⟨t, r, ?_, cl.returned ?_ ?_⟩
  · intro n hn
    have o := outs 1 (2*n) 2 _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)
    have hh : 2 * (n + c.h.length) ≤ ((shape c).at 0).size ∨ c.h = [] := by
      cases e : c.h with
      | nil => exact .inr rfl
      | cons a l =>
        left
        change _ ≤ 2 * c.inputs
        unfold Params.inputs
        rw [e, List.length_cons]
        omega
    have v : (firV (shape c).cap 0 c.h c.k n).Holds (envOf (shape c) s B)
        (Spec.fir c.h c.k (half s x) n) := by
      rcases hh with hh | hh
      · refine firV_ok (B := B) pl.ok c.h c.k n 4095 small.2 hh (fun i hi => ?_) small.1
        have hh : 2 * (n + c.h.length) ≤ 2 * c.inputs := hh
        exact Nat.le_of_lt_succ (hs (n+i) (by omega))
      · rw [hh]
        have z := shrV_ok (ρ := envOf (shape c) s B) pl.ok
          (const_ok (ρ := envOf (shape c) s B) (show 0 < 4294967296 by decide)) c.k
        exact z
    rw [← v.1] at o
    have i1 : y + 2*n + 2 ≤ t.memory.length := by
      rw [cl.size]; have := bY.inside; omega
    have i2 : y + 2*n + 2 ≤ 4294967296 := by
      have := bY.nowrap; omega
    have o' := (loadLE_ok t (y + 2*n) 2 i1 i2).symm.trans o
    rw [Option.some.injEq, fetch_bytes _ _ _ i2] at o'
    rw [← o']
    simp only [bytes, half, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one,
      Nat.add_assoc]
  · intro j w; match j with
    | 0 => cases w
    | 1 => exact List.mem_cons_self ..
    | 2 => exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    | j+3 => cases w
  · intro j; match j with
    | 0 => exact .inr (List.mem_cons_self ..)
    | 1 => exact .inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    | 2 => exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    | j+3 => exact .inl rfl

end VerifiedOpt.Fir

namespace VerifiedOpt.Fir5
/-- Five-tap binomial smoothing filter over a block of 16 outputs. -/
def params : Fir.Params := { h := [1, 4, 6, 4, 1], k := 4, N := 16 }
abbrev Implements := Fir.Implements params
def shape := Fir.shape params
def args := Fir.args
def expect := Fir.expect params
theorem prove {rom : Image} {ops : List Instr} {fuel : Nat} (code : Code rom ops)
    (acc : accepts shape ops rom.base rom.entry fuel args expect = true) : Implements rom :=
  Fir.prove code (by decide) acc
end VerifiedOpt.Fir5
