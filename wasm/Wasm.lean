import Lean
import VerifiedOpt.Spec
import Modules.Mean2
import Modules.Mean16
import Modules.Mean16Packed

/-! WebAssembly binaries against the specifications of the RISC-V proofs.

`VerifiedOpt.Spec` is the same file. Each theorem names the bytes of a `.wasm`
file: they decode to a module whose export meets the contract. -/
open Wasm2Lean VerifiedOpt
namespace Targets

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
  refine ⟨_, _root_.Mean2.decode_eq, ?_⟩
  intro σ host fuel mem w g a b
  refine ⟨_, (_root_.Mean2.f0.eq_succ host fuel mem w g a b).trans
    (_root_.Mean2.f0.n0.eq host fuel mem w g a b), ?_⟩
  have ha := a.isLt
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
  have l1 := Mem.readLE_lt mem.bytes a 2
  have l2 := Mem.readLE_lt mem.bytes (a + 2) 2
  have e : Mem.readLE mem.bytes a 4 =
      Mem.readLE mem.bytes a 2 + 65536 * Mem.readLE mem.bytes (a + 2) 2 := by
    simp only [Mem.readLE, Nat.add_assoc, Nat.reduceAdd]
    omega
  simp only [Mem.read32, Mem.read16, Mem.readN, BitVec.toNat_ofNat, e]
  omega

theorem all16 {x : Nat → Nat} (h : ∀ i, i < 16 → x i < 4096) :
    x 0 < 4096 ∧ x 1 < 4096 ∧ x 2 < 4096 ∧ x 3 < 4096 ∧ x 4 < 4096 ∧ x 5 < 4096 ∧ x 6 < 4096 ∧ x 7 < 4096 ∧ x 8 < 4096 ∧ x 9 < 4096 ∧ x 10 < 4096 ∧ x 11 < 4096 ∧ x 12 < 4096 ∧ x 13 < 4096 ∧ x 14 < 4096 ∧ x 15 < 4096 :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)⟩

theorem spec_sum (x : Nat → Nat) : Spec.mean16 x =
    (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13
      + x 14 + x 15) / 16 := by
  simp only [Spec.mean16, Spec.fir, List.replicate, Spec.dot, Nat.one_mul, Nat.add_zero,
    Nat.zero_add, Nat.reduceAdd, Nat.reducePow]
  congr 1
  omega

theorem fold (s : BitVec 32) (a b : Nat) (hs : s.toNat = a + 65536 * b) (h : a + b < 65536) :
    (I32.shrU (s * 65537#32) 20#32).toNat = (a + b) / 16 := by
  simp only [I32.shrU, show (20#32 &&& 31#32) = 20#32 from by decide, BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMod, hs]
  rw [show (a + 65536 * b) * 65537 = 4294967296 * b + (65536 * (a + b) + a) by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (show 65536 * (a + b) + a < 4294967296 by omega),
    show 1048576 = 65536 * 16 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt (show a < 65536 by omega), Nat.add_zero]

theorem mean16_packed_correct : Mean16 _root_.Mean16Packed.bytes := by
  refine ⟨_, _root_.Mean16Packed.decode_eq, ?_⟩
  intro σ host fuel mem w g p room small
  have e := (_root_.Mean16Packed.f0.eq_succ host fuel mem w g p).trans
    (_root_.Mean16Packed.f0.n0.eq host fuel mem w g p)
  have l : ∀ k, k + 4 ≤ 32 → mem.load32 (p.toNat + k) = some (mem.read32 (p.toNat + k)) :=
    fun k h => Mem.load32_eq_some (by omega)
  rw [l 0 (by decide), l 4 (by decide), l 8 (by decide), l 12 (by decide), l 16 (by decide), l 20 (by decide), l 24 (by decide), l 28 (by decide)] at e
  simp only [optK] at e
  refine ⟨_, e, ?_⟩
  have small := all16 small
  simp only [sample, Nat.reduceMul] at small
  rw [spec_sum]
  simp only [sample, Nat.reduceMul]
  have two : ∀ (u v : BitVec 32) (a b c d : Nat), u.toNat = a + 65536*b → v.toNat = c + 65536*d →
      a + c < 65536 → b + d < 65536 → (u + v).toNat = (a + c) + 65536 * (b + d) := by
    intro u v a b c d hu hv h1 h2
    rw [BitVec.toNat_add, hu, hv, Nat.mod_eq_of_lt (by omega)]
    omega
  have r : ∀ k, (mem.read32 (p.toNat + k)).toNat =
      (mem.read16 (p.toNat + k)).toNat + 65536 * (mem.read16 (p.toNat + (k + 2))).toNat := fun k => by
    rw [pair, Nat.add_assoc p.toNat k 2]
  have s0 := r 0
  simp only [Nat.reduceAdd] at s0
  have r1 := r 4
  simp only [Nat.reduceAdd] at r1
  have s1 := two _ _ _ _ _ _ r1 s0 (by omega) (by omega)
  have r2 := r 8
  simp only [Nat.reduceAdd] at r2
  have s2 := two _ _ _ _ _ _ r2 s1 (by omega) (by omega)
  have r3 := r 12
  simp only [Nat.reduceAdd] at r3
  have s3 := two _ _ _ _ _ _ r3 s2 (by omega) (by omega)
  have r4 := r 16
  simp only [Nat.reduceAdd] at r4
  have s4 := two _ _ _ _ _ _ r4 s3 (by omega) (by omega)
  have r5 := r 20
  simp only [Nat.reduceAdd] at r5
  have s5 := two _ _ _ _ _ _ r5 s4 (by omega) (by omega)
  have r6 := r 24
  simp only [Nat.reduceAdd] at r6
  have s6 := two _ _ _ _ _ _ r6 s5 (by omega) (by omega)
  have r7 := r 28
  simp only [Nat.reduceAdd] at r7
  have s7 := two _ _ _ _ _ _ r7 s6 (by omega) (by omega)
  rw [fold _ _ _ s7 (by omega)]
  congr 1
  omega

theorem mean16_correct : Mean16 _root_.Mean16.bytes := by
  refine ⟨_, _root_.Mean16.decode_eq, ?_⟩
  intro σ host fuel mem w g p room small
  have e := (_root_.Mean16.f0.eq_succ host fuel mem w g p).trans
    (_root_.Mean16.f0.n0.eq host fuel mem w g p)
  have l : ∀ k, k + 2 ≤ 32 → mem.load16 (p.toNat + k) = some (mem.read16 (p.toNat + k)) :=
    fun k h => Mem.load16_eq_some (by omega)
  rw [l 0 (by decide), l 2 (by decide), l 4 (by decide), l 6 (by decide), l 8 (by decide), l 10 (by decide), l 12 (by decide), l 14 (by decide), l 16 (by decide), l 18 (by decide), l 20 (by decide), l 22 (by decide), l 24 (by decide), l 26 (by decide), l 28 (by decide), l 30 (by decide)] at e
  simp only [optK] at e
  refine ⟨_, e, ?_⟩
  have small := all16 small
  simp only [sample, Nat.reduceMul] at small
  rw [spec_sum]
  simp only [sample, Nat.reduceMul]
  simp only [I32.shrU, show (4#32 &&& 31#32) = 4#32 from by decide, BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [Nat.mod_eq_of_lt (by omega)]
  congr 1
  omega

/-! ## The contracts are satisfiable -/

theorem mean16_inhabited : ∃ (mem : Mem) (p : BitVec 32), p.toNat + 32 ≤ mem.size ∧
    ∀ i, i < 16 → sample mem p.toNat i < 4096 := by
  refine ⟨⟨⟨Array.replicate 32 0⟩, 1⟩, 0#32, by simp [Mem.size, ByteArray.size], fun i hi => ?_⟩
  have z : ∀ j, ((⟨Array.replicate 32 0⟩ : ByteArray).get! j).toNat = 0 := by
    intro j
    rw [ba_get!]
    simp only [Array.getElem?_replicate]
    split <;> rfl
  simp only [sample, Mem.read16, Mem.readN, Mem.readLE, z, BitVec.toNat_ofNat]
  decide

open Lean in
run_meta do
  for name in [``mean2_correct, ``mean16_correct, ``mean16_packed_correct, ``mean16_inhabited] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms in {name}: {axs}"
    logInfo m!"{name}: {axs}"

end Targets
