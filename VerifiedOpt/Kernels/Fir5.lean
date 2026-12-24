import VerifiedOpt.Kernels.Fir

open Machine.RiscV RV2Lean
namespace VerifiedOpt.Fir5
/-- Five-tap binomial smoothing filter over a block of 16 outputs. -/
def params : Fir.Params := { h := [1, 4, 6, 4, 1], k := 4, N := 16 }
abbrev Implements := Fir.Implements params
def shape := Fir.shape params
def args := Fir.args
def expect := Fir.expect params
theorem prove {rom : Image} {ops : List Instr} {fuel : Nat} (code : Code rom ops)
    (acc : accepts shape ops rom.base rom.entry fuel args expect = true) : Implements rom fuel :=
  Fir.prove code (by decide) acc
end VerifiedOpt.Fir5
