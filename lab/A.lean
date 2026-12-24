import RV2Lean.Rules
open Machine.RiscV RV2Lean
#check @Nat.and_div_two
#check @Nat.two_pow_add_eq_or_of_lt
#check @Nat.and_mod_two_pow
#check @Nat.mul_add_div
#check @List.getElem?_set
#check @List.getD_eq_getElem?_getD
example (a b c : Nat) (h : (a+b) % 4294967296 * c = 5) : (a+b) % 4294967296 * c < 6 := by omega
example (s : State) (r d : Reg) (v : Nat) (hd : d ≠ 0) : read (write s d v) r = if r = d then mask v else read s r := by
  simp only [read, write, hd, if_false]; split <;> simp_all [mask_mask]
