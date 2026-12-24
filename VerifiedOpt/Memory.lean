import VerifiedOpt.Value
import RV2Lean.Bytes

/-! Symbolic memory: disjoint regions at unknown aligned addresses, and a log
of writes. Reads are answered from the log or from the initial content. -/
open Machine.RiscV RV2Lean
namespace VerifiedOpt

structure Region where
  size : Nat
  /-- inclusive bound promised for each initial byte -/
  cap : Nat → Nat := fun _ => 255
  writable : Bool := false
  /-- alignment of the start address: 1, 2 or 4 -/
  align : Nat := 4

abbrev Shape := List Region
def Shape.at (C : Shape) (j : Nat) : Region := C.getD j { size := 0 }
def Shape.cap (C : Shape) : Caps := fun j o => (C.at j).cap o

def byteAt (m : List Byte) (i : Nat) : Nat := (m[i]?.getD 0).val

/-- How a shape sits in one concrete memory. -/
structure Placed (C : Shape) (ρ : Env) (m : List Byte) : Prop where
  ok : ρ.Ok C.cap
  inside : ∀ j, ρ.base j + (C.at j).size ≤ m.length
  below : ∀ j, ρ.base j + (C.at j).size ≤ 4294967296
  aligned : ∀ j, ρ.base j % (C.at j).align = 0
  apart : ∀ i j, i ≠ j → (C.at i).writable = true →
    ρ.base i + (C.at i).size ≤ ρ.base j ∨ ρ.base j + (C.at j).size ≤ ρ.base i
  init : ∀ j o, o < (C.at j).size → ρ.byte j o = byteAt m (ρ.base j + o)

/-! Little-endian assembly of bytes. -/

def bytes (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bytes f n + f n * 256^n

theorem fetch_bytes (m : List Byte) (p w : Nat) (h : p + w ≤ 4294967296) :
    Stride.fetch m p w = bytes (fun i => byteAt m (p+i)) w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have e := ih (by omega)
    unfold Stride.fetch at e ⊢
    rw [List.range_succ, List.map_append, List.sum_append, e]
    have : mask (p+w) = p+w := Nat.mod_eq_of_lt (show p+w < 4294967296 by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, this]
    rfl

theorem bytes_congr {f g : Nat → Nat} {w : Nat} (h : ∀ i, i < w → f i = g i) :
    bytes f w = bytes g w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [bytes, bytes, ih (fun i hi => h i (by omega)), h w (by omega)]

theorem bytes_lt {f : Nat → Nat} {w : Nat} (h : ∀ i, i < w → f i < 256) :
    bytes f w < 256^w := by
  induction w with
  | zero => simp [bytes]
  | succ w ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := Nat.mul_le_mul_right (256^w) (show f w ≤ 255 by have := h w (by omega); omega)
    rw [bytes, Nat.pow_succ]
    omega

theorem bytes_slice (x d w : Nat) :
    bytes (fun i => x / 256^(d+i) % 256) w = x / 256^d % 256^w := by
  induction w with
  | zero => simp [bytes, Nat.mod_one]
  | succ w ih =>
    rw [bytes, ih, Nat.pow_succ, Nat.mod_mul, Nat.pow_add, Nat.div_div_eq_div_mul,
      Nat.mul_comm (256^w)]

theorem byteAt_lt (m : List Byte) (i : Nat) : byteAt m i < 256 := (m[i]?.getD 0).isLt

/-! The write log. -/

structure Wr where
  j : Nat
  off : Nat
  w : Nat
  v : V

def Wr.addr (ρ : Env) (e : Wr) : Nat := ρ.base e.j + e.off

structure Wr.Ok (C : Shape) (ρ : Env) (e : Wr) : Prop where
  fits : e.off + e.w ≤ (C.at e.j).size
  write : (C.at e.j).writable = true
  holds : e.v.Holds ρ (e.v.p.val ρ % 4294967296)

def replay (ρ : Env) : List Wr → List Byte → List Byte
  | [], m => m
  | e :: t, m => Stride.put (replay ρ t m) (e.addr ρ) e.w (e.v.p.val ρ % 4294967296)

theorem replay_length (ρ : Env) (l : List Wr) (m : List Byte) :
    (replay ρ l m).length = m.length := by
  induction l with
  | nil => rfl
  | cons e t ih => rw [replay, Stride.length_put, ih]

theorem put_away (m : List Byte) (p w x i : Nat) (h : p + w ≤ 4294967296)
    (away : i < p ∨ p + w ≤ i) : (Stride.put m p w x)[i]? = m[i]? := by
  apply Stride.get_put
  intro j hj
  have : mask (p+j) = p+j := Nat.mod_eq_of_lt (show p+j < 4294967296 by omega)
  omega

/-- Everything outside the writable regions is untouched. -/
theorem replay_frame {C : Shape} {ρ : Env} {m : List Byte} (pl : Placed C ρ m) (l : List Wr)
    (ok : ∀ e ∈ l, e.Ok C ρ) (i : Nat)
    (out : ∀ j, (C.at j).writable = true → i < ρ.base j ∨ ρ.base j + (C.at j).size ≤ i) :
    (replay ρ l m)[i]? = m[i]? := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    have a := ok e (List.mem_cons_self ..)
    have b := pl.below e.j
    have := a.fits
    have o := out e.j a.write
    rw [replay, put_away _ _ _ _ _ (by unfold Wr.addr; omega) (by unfold Wr.addr; omega)]
    exact ih (fun e h => ok e (List.mem_cons_of_mem _ h))

def bytesE (j off : Nat) : Nat → E
  | 0 => .nil
  | n+1 => E.insert (256^n) (.byte j (off+n)) (bytesE j off n)

theorem val_bytesE (ρ : Env) (j off w : Nat) :
    (bytesE j off w).val ρ = bytes (fun i => ρ.byte j (off+i)) w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [bytesE, E.val_insert, ih, bytes, E.val, Nat.mul_comm (256^w), Nat.add_comm]

def lookup (cap : Caps) (j off w : Nat) : List Wr → Option V
  | [] => if Nat.ble w 4 then some (mk cap (bytesE j off w) 4294967295) else none
  | e :: t =>
    if Nat.beq e.j j then
      if Nat.ble e.off off && Nat.ble (off+w) (e.off+e.w) then
        some (lowV cap (shrV cap e.v (8*(off-e.off))) (8*w))
      else if Nat.ble (e.off+e.w) off || Nat.ble (off+w) e.off then lookup cap j off w t
      else none
    else lookup cap j off w t

theorem fetch_away (m : List Byte) (p w x q n : Nat) (hp : p + w ≤ 4294967296)
    (hq : q + n ≤ 4294967296) (h : q + n ≤ p ∨ p + w ≤ q) :
    Stride.fetch (Stride.put m p w x) q n = Stride.fetch m q n := by
  rw [fetch_bytes _ _ _ hq, fetch_bytes _ _ _ hq]
  apply bytes_congr
  intro i hi
  unfold byteAt
  rw [put_away _ _ _ _ _ hp (by omega)]

theorem fetch_inside (m : List Byte) (p w x d n : Nat) (hp : p + w ≤ 4294967296)
    (hm : p + w ≤ m.length) (h : d + n ≤ w) :
    Stride.fetch (Stride.put m p w x) (p+d) n = x / 256^d % 256^n := by
  rw [fetch_bytes _ _ _ (by omega), ← bytes_slice]
  apply bytes_congr
  intro i hi
  have e := Flow.Layout.writtenByte m p w x (p+d+i) ⟨hm, hp⟩ (by omega)
  unfold byteAt
  rw [e, show p+d+i-p = d+i by omega]

theorem lookup_ok {C : Shape} {ρ : Env} {m : List Byte} (pl : Placed C ρ m)
    {j off w : Nat} (fits : off + w ≤ (C.at j).size) :
    ∀ (l : List Wr), (∀ e ∈ l, e.Ok C ρ) → ∀ {v : V}, lookup C.cap j off w l = some v →
      v.Holds ρ (Stride.fetch (replay ρ l m) (ρ.base j + off) w) := by
  have hb := pl.below j
  intro l
  induction l with
  | nil =>
    intro _ v h
    simp only [lookup] at h
    split at h
    next hw =>
      cases h
      rw [Nat.ble_eq] at hw
      have e : Stride.fetch (replay ρ [] m) (ρ.base j + off) w = (bytesE j off w).val ρ := by
        rw [replay, fetch_bytes _ _ _ (by omega), val_bytesE]
        apply bytes_congr
        intro i hi
        rw [pl.init j (off+i) (by omega), Nat.add_assoc]
      have lt : Stride.fetch (replay ρ [] m) (ρ.base j + off) w < 256^w := by
        rw [fetch_bytes _ _ _ (by omega)]
        exact bytes_lt (fun i _ => byteAt_lt ..)
      have le : 256^w ≤ 256^4 := Nat.pow_le_pow_right (by decide) hw
      have num : 256^4 = 4294967296 := rfl
      exact mk_ok pl.ok (by rw [← e]; omega) (by omega)
    · contradiction
  | cons e t ih =>
    intro ok v h
    have a := ok e (List.mem_cons_self ..)
    have rest := @ih (fun e h => ok e (List.mem_cons_of_mem _ h))
    have eb := pl.below e.j
    have ei := pl.inside e.j
    have ef := a.fits
    simp only [lookup] at h
    rw [replay]
    split at h
    next same =>
      rw [Nat.beq_eq] at same
      split at h
      next inside =>
        simp only [Bool.and_eq_true, Nat.ble_eq] at inside
        cases h
        have p : ρ.base j + off = e.addr ρ + (off - e.off) := by
          unfold Wr.addr; rw [same]; omega
        rw [p, fetch_inside _ _ _ _ _ _ (by unfold Wr.addr; omega)
          (by rw [replay_length]; unfold Wr.addr; omega) (by omega)]
        have q : ∀ n, 256^n = 2^(8*n) := fun n => by rw [Nat.pow_mul]
        rw [q, q]
        exact lowV_ok pl.ok (shrV_ok pl.ok a.holds _) _
      split at h
      next away =>
        simp only [Bool.or_eq_true, Nat.ble_eq] at away
        rw [fetch_away _ _ _ _ _ _ (by unfold Wr.addr; omega) (by omega)
          (by unfold Wr.addr; rw [same]; omega)]
        exact rest h
      · contradiction
    next differ =>
      rw [Nat.beq_eq] at differ
      have ap := pl.apart e.j j differ a.write
      rw [fetch_away _ _ _ _ _ _ (by unfold Wr.addr; omega) (by omega)
        (by unfold Wr.addr; omega)]
      exact rest h

end VerifiedOpt
