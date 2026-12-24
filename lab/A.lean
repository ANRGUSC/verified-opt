import VerifiedOpt.Kernels.Mean2
open Machine.RiscV RV2Lean VerifiedOpt
#print axioms VerifiedOpt.accepts_ok
def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x33, 0x85, 0xa5, 0x00), -- add a0,a1,a0
    (0xb3, 0x35, 0xb5, 0x00), -- sltu a1,a0,a1
    (0x13, 0x55, 0x15, 0x00), -- srli a0,a0,1
    (0x93, 0x95, 0xf5, 0x01), -- slli a1,a1,31
    (0x33, 0x65, 0xb5, 0x00), -- or a0,a0,a1
    (0x67, 0x80, 0x00, 0x00) ]
#eval (image.text.map (fun c => decode (word c)))
def ops : List Instr := [.add 10 11 10, .sltu 11 10 11, .srli 10 10 1, .slli 11 11 31, .or 10 10 11, .jalr 0 1 0]
theorem code : Code image ops := ⟨by decide +kernel⟩
theorem correct : Mean2.Implements image := Mean2.prove (fuel := 100) code (by decide +kernel)
#print axioms correct
deriving instance Repr for E
deriving instance Repr for V
#eval (run Mean2.shape ops image.base 1 100 (start Mean2.shape image.entry Mean2.args)).map (fun s => (s.pc, s.get 10))
#eval Mean2.expect.result
