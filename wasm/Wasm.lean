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

/-- `u` packs the sums `a` and `b` of `n` samples each. -/
def Packs (n : Nat) (u : BitVec 32) (a b : Nat) : Prop :=
  u.toNat = a + 65536 * b ∧ a ≤ n * 4095 ∧ b ≤ n * 4095

theorem Packs.add {n m : Nat} {u v : BitVec 32} {a b c d : Nat} (hu : Packs n u a b)
    (hv : Packs m v c d) (h : n + m ≤ 8) : Packs (n + m) (u + v) (a + c) (b + d) := by
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨v1, v2, v3⟩ := hv
  refine ⟨?_, by omega, by omega⟩
  rw [BitVec.toNat_add, u1, v1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Packs.fold {u : BitVec 32} {a b : Nat} (h : Packs 8 u a b) :
    (I32.shrU (u * 65537#32) 20#32).toNat = (a + b) / 16 :=
  Targets.fold u a b h.1 (by have := h.2; omega)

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
  have r : ∀ i, i < 8 → Packs 1 (mem.read32 (p.toNat + 4*i))
      (sample mem p.toNat (2*i)) (sample mem p.toNat (2*i+1)) := by
    intro i hi
    have h0 := small (2*i) (by omega)
    have h1 := small (2*i+1) (by omega)
    refine ⟨?_, by omega, by omega⟩
    rw [pair]
    unfold sample
    rw [show p.toNat + 2*(2*i) = p.toNat + 4*i by omega,
      show p.toNat + 2*(2*i+1) = p.toNat + 4*i + 2 by omega]
  have s := (r 7 (by decide)).add ((r 6 (by decide)).add ((r 5 (by decide)).add ((r 4 (by decide)).add ((r 3 (by decide)).add ((r 2 (by decide)).add ((r 1 (by decide)).add (r 0 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  refine (Packs.fold s).trans ?_
  rw [spec_sum]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- `u` is the sum `a` of `n` samples. -/
def Sums (n : Nat) (u : BitVec 32) (a : Nat) : Prop := u.toNat = a ∧ a ≤ n * 4095

theorem Sums.add {n m : Nat} {u v : BitVec 32} {a b : Nat} (hu : Sums n u a) (hv : Sums m v b)
    (h : n + m ≤ 16) : Sums (n + m) (u + v) (a + b) := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨v1, v2⟩ := hv
  exact ⟨by rw [BitVec.toNat_add, u1, v1, Nat.mod_eq_of_lt (by omega)], by omega⟩

/-- The compiler truncates a partial sum to 16 bits, which changes nothing. -/
theorem Sums.mask {n : Nat} {u : BitVec 32} {a : Nat} (hu : Sums n u a) (h : n ≤ 16 := by decide) :
    Sums n (u &&& 65535#32) a := by
  obtain ⟨u1, u2⟩ := hu
  refine ⟨?_, u2⟩
  rw [BitVec.toNat_and, u1, show (65535#32).toNat = 2^16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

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
  have t : ∀ i, i < 16 → Sums 1 (BitVec.setWidth 32 (mem.read16 (p.toNat + 2*i)))
      (sample mem p.toNat i) := by
    intro i hi
    have h := small i hi
    refine ⟨?_, by omega⟩
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  have s := ((((((((((((((((t 0 (by decide)).add (t 1 (by decide)) (by decide)).add (t 2 (by decide)) (by decide)).add (t 3 (by decide)) (by decide)).add (t 4 (by decide)) (by decide)).add (t 5 (by decide)) (by decide)).mask.add (t 6 (by decide)) (by decide)).add (t 7 (by decide)) (by decide)).add (t 8 (by decide)) (by decide)).add (t 9 (by decide)) (by decide)).add (t 10 (by decide)) (by decide)).add (t 11 (by decide)) (by decide)).add (t 12 (by decide)) (by decide)).add (t 13 (by decide)) (by decide)).add (t 14 (by decide)) (by decide)).add (t 15 (by decide)) (by decide))
  have q : ∀ (u : BitVec 32) (a : Nat), Sums 16 u a → (I32.shrU u 4#32).toNat = a / 16 := by
    intro u a h
    simp only [I32.shrU, show (4#32 &&& 31#32) = 4#32 from by decide, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight, h.1, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow,
      Nat.reduceMod]
  refine (q _ _ s).trans ?_
  rw [spec_sum]

/-! ## The contracts are satisfiable -/

theorem mean16_inhabited : ∃ (mem : Mem) (p : BitVec 32), p.toNat + 32 ≤ mem.size ∧
    ∀ i, i < 16 → sample mem p.toNat i < 4096 := by
  refine ⟨⟨⟨Array.replicate 32 0⟩, 1⟩, 0#32, by simp [Mem.size, ByteArray.size], fun i hi => ?_⟩
  have z : ∀ j, ((⟨Array.replicate 32 0⟩ : ByteArray).get! j).toNat = 0 := by
    intro j
    rw [Mem.ba_get!]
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
