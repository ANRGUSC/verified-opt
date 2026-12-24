import VerifiedOpt.Spec
import Modules.Mean2
import Modules.Mean16
import Modules.Mean16Packed

/-! WebAssembly binaries against the specifications of the RISC-V proofs.

`VerifiedOpt.Spec` is the same file. Each theorem names the bytes of a `.wasm`
file: they decode to a module whose export meets the contract. -/
open Wasm2Lean VerifiedOpt
namespace Targets

/-- `bytes` decodes to a module and function 0 of that module is `f`. -/
def Runs (bytes : List Nat) (args : List Value) (g : BitVec 32) (r : BitVec 32) : Prop :=
  ∃ m, decode bytes = some m ∧ ∀ {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ),
    True → invoke host (fuel + 1) m 0 args ⟨mem, [.i32 g], w⟩ = .ok [.i32 r] ⟨mem, [.i32 g], w⟩

/-! ## mean2 -/

/-- For every pair of words, host, memory and positive fuel, the export returns
the exact mean and leaves the store unchanged. -/
def Mean2 (bytes : List Nat) : Prop :=
  ∃ m, decode bytes = some m ∧
    ∀ {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g a b : BitVec 32),
    ∃ r, invoke host (fuel + 1) m 0 [.i32 a, .i32 b] ⟨mem, [.i32 g], w⟩ =
        .ok [.i32 r] ⟨mem, [.i32 g], w⟩ ∧
      r.toNat = Spec.mean2 a.toNat b.toNat

theorem mean2_correct : Mean2 _root_.Mean2.bytes := by
  refine ⟨_, _root_.Mean2.decode_eq, fun host fuel mem w g a b => ⟨_, ?_, ?_⟩⟩
  · exact (_root_.Mean2.f0.eq_succ host fuel mem w g a b).trans
      (_root_.Mean2.f0.n0.eq host fuel mem w g a b)
  · have ha := a.isLt
    have hb := b.isLt
    simp only [I64.shrU, show (1#64 &&& 63#64) = 1#64 from by decide, BitVec.toNat_setWidth,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, Spec.mean2]
    omega

/-! ## mean16 -/

/-- Little-endian unsigned halfword `i` of the array at `p`. -/
def sample (mem : Mem) (p i : Nat) : Nat := (mem.read16 (p + 2*i)).toNat

/-- For 16 samples below 4096 inside memory, the export returns the exact mean
and leaves the store unchanged. -/
def Mean16 (bytes : List Nat) : Prop :=
  ∃ m, decode bytes = some m ∧
    ∀ {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g p : BitVec 32),
    p.toNat + 32 ≤ mem.size → (∀ i, i < 16 → sample mem p.toNat i < 4096) →
    ∃ r, invoke host (fuel + 1) m 0 [.i32 p] ⟨mem, [.i32 g], w⟩ =
        .ok [.i32 r] ⟨mem, [.i32 g], w⟩ ∧
      r.toNat = Spec.mean16 (sample mem p.toNat)

theorem pair (mem : Mem) (a : Nat) :
    (mem.read32 a).toNat = (mem.read16 a).toNat + 65536 * (mem.read16 (a + 2)).toNat := by
  have l1 := readLE_lt mem.bytes a 2
  have l2 := readLE_lt mem.bytes (a + 2) 2
  have e : Mem.readLE mem.bytes a 4 =
      Mem.readLE mem.bytes a 2 + 65536 * Mem.readLE mem.bytes (a + 2) 2 := by
    simp only [Mem.readLE, Nat.add_assoc]
    omega
  simp only [Mem.read32, Mem.read16, Mem.readN, BitVec.toNat_ofNat, e]
  omega

theorem spec_sum (x : Nat → Nat) : Spec.mean16 x =
    (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13
      + x 14 + x 15) / 16 := by
  simp only [Spec.mean16, Spec.fir, List.replicate, Spec.dot, Nat.one_mul, Nat.add_zero,
    Nat.zero_add, Nat.reduceAdd, Nat.reducePow]
  congr 1
  omega

theorem mean16_correct : Mean16 _root_.Mean16.bytes := by
  refine ⟨_, _root_.Mean16.decode_eq, fun host fuel mem w g p room small => ⟨_, ?_, ?_⟩⟩
  · refine (_root_.Mean16.f0.eq_succ host fuel mem w g p).trans
      ((_root_.Mean16.f0.n0.eq host fuel mem w g p).trans ?_)
    simp only [Mem.load16_eq_some (m := mem) (show p.toNat + _ + 2 ≤ mem.size by omega), optK]
    rfl
  · sorry

theorem mean16_packed_correct : Mean16 _root_.Mean16Packed.bytes := by
  refine ⟨_, _root_.Mean16Packed.decode_eq, fun host fuel mem w g p room small => ⟨_, ?_, ?_⟩⟩
  · refine (_root_.Mean16Packed.f0.eq_succ host fuel mem w g p).trans
      ((_root_.Mean16Packed.f0.n0.eq host fuel mem w g p).trans ?_)
    rw [Mem.load32_eq_some (by omega), Mem.load32_eq_some (by omega), Mem.load32_eq_some (by omega),
      Mem.load32_eq_some (by omega), Mem.load32_eq_some (by omega), Mem.load32_eq_some (by omega),
      Mem.load32_eq_some (by omega), Mem.load32_eq_some (by omega)]
    rfl
  · have q := fun i h => small i h
    simp only [I32.shrU, show (20#32 &&& 31#32) = 20#32 from by decide,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, pair, spec_sum]
    trace_state
    sorry

end Targets
