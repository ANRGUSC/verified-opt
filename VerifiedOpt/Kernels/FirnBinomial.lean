import VerifiedOpt.Kernels.FirN

/-! The five-tap binomial filter for every positive multiple of four outputs. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt.FirnBinomial

def params : FirN.Params := { h := [1, 4, 6, 4, 1], k := 4 }
abbrev Implements := FirN.Implements params

theorem prove {rom : Image} {ops : List Instr} (p : FirN.Plan) (code : Code rom ops)
    (ok : FirN.cert params p ops rom.base rom.entry = true) : Implements rom p.cost :=
  FirN.prove code ok

end VerifiedOpt.FirnBinomial
