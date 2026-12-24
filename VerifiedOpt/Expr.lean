import RV2Lean.Rules

/-! Linear forms over 32-bit atoms, with a sound normaliser.

A register is described by a polynomial `p` whose value modulo 2^32 is the
register, and by an inclusive upper bound. Shifts, masks and byte selection
stay linear: `(x + 2^k*y) / 2^k = y + x / 2^k`. This is what lets one checker
relate scalar compiler output to code that packs several samples in a word. -/
namespace VerifiedOpt

/-- `cons c a r` is `c*a + r`. The other constructors are atoms, except `nil`. -/
inductive E where
  | nil
  | cons (c : Nat) (a rest : E)
  /-- the constant 1 -/
  | one
  /-- value of a register at entry -/
  | reg (r : Nat)
  /-- start address of a memory region -/
  | base (j : Nat)
  /-- initial content of a byte of a region -/
  | byte (j off : Nat)
  /-- exact quotient by a power of two -/
  | shr (p : E) (k : Nat)
  /-- an operation on two words that the normaliser does not interpret -/
  | bin (tag : Nat) (a b : E)

structure Env where
  reg : Nat → Nat
  base : Nat → Nat
  byte : Nat → Nat → Nat

/-- Uninterpreted by the normaliser, but not by the semantics. -/
def binop (tag x y : Nat) : Nat :=
  if tag = 0 then x &&& y
  else if tag = 1 then x * y % 4294967296
  else if tag = 2 then (if x < y then 1 else 0)
  else if tag = 3 then x ||| y
  else x ^^^ y

theorem binop_lt (tag : Nat) {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    binop tag x y < 4294967296 := by
  unfold binop
  split
  · exact Nat.lt_of_le_of_lt Nat.and_le_left hx
  split
  · exact Nat.mod_lt _ (by decide)
  split
  · split <;> decide
  split
  · exact Nat.or_lt_two_pow (n := 32) hx hy
  · exact Nat.xor_lt_two_pow (n := 32) hx hy

namespace E

def val (ρ : Env) : E → Nat
  | nil => 0
  | cons c a r => c * a.val ρ + r.val ρ
  | one => 1
  | reg r => ρ.reg r
  | base j => ρ.base j
  | byte j o => ρ.byte j o
  | shr p k => p.val ρ / 2^k
  | bin t a b => binop t (a.val ρ % 4294967296) (b.val ρ % 4294967296)

def eqb : E → E → Bool
  | nil, nil => true
  | cons c a r, cons c' a' r' => Nat.beq c c' && (eqb a a' && eqb r r')
  | one, one => true
  | reg r, reg r' => Nat.beq r r'
  | base r, base r' => Nat.beq r r'
  | byte j o, byte j' o' => Nat.beq j j' && Nat.beq o o'
  | shr p k, shr p' k' => Nat.beq k k' && eqb p p'
  | bin t a b, bin t' a' b' => Nat.beq t t' && (eqb a a' && eqb b b')
  | _, _ => false

theorem eqb_sound (a b : E) (h : eqb a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [eqb]
  | one => cases b <;> simp_all [eqb]
  | reg r => cases b <;> simp_all [eqb]
  | base r => cases b <;> simp_all [eqb]
  | byte j o => cases b <;> simp_all [eqb]
  | cons c x r ih1 ih2 =>
    cases b <;> simp only [eqb, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, ih1 _ h2, ih2 _ h3]
  | shr p k ih =>
    cases b <;> simp only [eqb, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, ih _ h2]
  | bin t x y ih1 ih2 =>
    cases b <;> simp only [eqb, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, ih1 _ h2, ih2 _ h3]

/-- Only the canonical order depends on this key, never soundness. -/
def key : E → Nat
  | base j => j
  | reg r => 16 + r
  | byte j o => 64 + j * 1048576 + o
  | shr p k => 1099511627776 + (p.key * 31 + k) % 1099511627776
  | bin t a b => 2199023255552 + (a.key * 31 + b.key * 8191 + t) % 1099511627776
  | cons c a r => (c * 7 + a.key * 131 + r.key * 8191) % 1099511627776
  | nil => 1
  | one => 1125899906842624

def insert (c : Nat) (a : E) : E → E
  | cons c' a' r =>
    if Nat.ble a.key a'.key then
      if eqb a a' then cons (c + c') a' r else cons c a (cons c' a' r)
    else cons c' a' (insert c a r)
  | e => cons c a e

theorem val_insert (ρ : Env) (c : Nat) (a p : E) :
    (insert c a p).val ρ = c * a.val ρ + p.val ρ := by
  induction p with
  | cons c' a' r _ ih =>
    unfold insert
    split
    · split
      next h => rw [eqb_sound _ _ h]; simp only [val]; rw [Nat.add_mul]; omega
      · rfl
    · simp only [val, ih]; omega
  | _ => rfl

/-- Exact sum. Coefficients are not reduced. -/
def addX : E → E → E
  | nil, q => q
  | cons c a r, q => insert c a (addX r q)
  | p, q => insert 1 p q

theorem val_addX (ρ : Env) (p q : E) : (addX p q).val ρ = p.val ρ + q.val ρ := by
  induction p with
  | nil => simp [addX, val]
  | cons c a r _ ih => simp only [addX, val_insert, ih, val]; omega
  | _ => simp only [addX, val_insert, Nat.one_mul]

/-- Coefficients modulo 2^32, without zero terms. -/
def reduce : E → E
  | cons c a r =>
    let d := c % 4294967296
    if Nat.beq d 0 then reduce r else cons d a (reduce r)
  | e => e

theorem mulmod (c a : Nat) : c % 4294967296 * a % 4294967296 = c * a % 4294967296 :=
  Nat.mod_mul_mod ..

theorem val_reduce (ρ : Env) (p : E) :
    (reduce p).val ρ % 4294967296 = p.val ρ % 4294967296 := by
  induction p with
  | cons c a r _ ih =>
    have h := mulmod c (a.val ρ)
    simp only [reduce]
    split
    next z =>
      rw [Nat.beq_eq] at z
      rw [z, Nat.zero_mul] at h
      simp only [val]
      omega
    · simp only [val]
      omega
  | _ => rfl

def scale (k : Nat) : E → E
  | nil => nil
  | cons c a r => cons (c * k) a (scale k r)
  | e => cons k e nil

theorem val_scale (ρ : Env) (k : Nat) (p : E) : (scale k p).val ρ = k * p.val ρ := by
  induction p with
  | nil => rfl
  | cons c a r _ ih =>
    simp only [scale, val, ih, Nat.mul_add]
    rw [Nat.mul_comm c k, Nat.mul_assoc]
  | _ => simp [scale, val]

def add (p q : E) := reduce (addX p q)
def smul (k : Nat) (p : E) := reduce (scale k p)

theorem val_add (ρ : Env) (p q : E) :
    (add p q).val ρ % 4294967296 = (p.val ρ + q.val ρ) % 4294967296 := by
  rw [add, val_reduce, val_addX]

theorem val_smul (ρ : Env) (k : Nat) (p : E) :
    (smul k p).val ρ % 4294967296 = k * p.val ρ % 4294967296 := by
  rw [smul, val_reduce, val_scale]

/-! Division by `d` coefficient by coefficient. -/

def quo (d : Nat) : E → E
  | cons c a r => let q := c / d; if Nat.beq q 0 then quo d r else cons q a (quo d r)
  | _ => nil

def rem (d : Nat) : E → E
  | cons c a r => let q := c % d; if Nat.beq q 0 then rem d r else cons q a (rem d r)
  | e => e

theorem quo_rem (ρ : Env) (d : Nat) (p : E) :
    p.val ρ = d * (quo d p).val ρ + (rem d p).val ρ := by
  induction p with
  | cons c a r _ ih =>
    have split1 : c * a.val ρ = d * (c / d * a.val ρ) + c % d * a.val ρ := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
    have hq : (quo d (cons c a r)).val ρ = c / d * a.val ρ + (quo d r).val ρ := by
      simp only [quo]
      split
      next z => rw [Nat.beq_eq] at z; rw [z, Nat.zero_mul, Nat.zero_add]
      · rfl
    have hr : (rem d (cons c a r)).val ρ = c % d * a.val ρ + (rem d r).val ρ := by
      simp only [rem]
      split
      next z => rw [Nat.beq_eq] at z; rw [z, Nat.zero_mul, Nat.zero_add]
      · rfl
    rw [hq, hr, Nat.mul_add]
    simp only [val]
    omega
  | _ => simp [quo, rem, val]

/-! Inclusive bounds from the caps on input bytes. -/

/-- Everything the caller promises about atoms. -/
structure _root_.VerifiedOpt.Env.Ok (cap : Nat → Nat → Nat) (ρ : Env) : Prop where
  reg : ∀ r, ρ.reg r < 4294967296
  base : ∀ j, ρ.base j < 4294967296
  byte : ∀ j o, ρ.byte j o ≤ cap j o

def hi (cap : Nat → Nat → Nat) : E → Nat
  | nil => 0
  | cons c a r => c * a.hi cap + r.hi cap
  | one => 1
  | reg _ => 4294967295
  | base _ => 4294967295
  | byte j o => cap j o
  | shr p k => p.hi cap / 2^k
  | bin t _ _ => if Nat.beq t 2 then 1 else 4294967295

theorem val_le {cap : Nat → Nat → Nat} {ρ : Env} (ok : ρ.Ok cap) (p : E) :
    p.val ρ ≤ p.hi cap := by
  induction p with
  | nil => exact Nat.le_refl _
  | one => exact Nat.le_refl _
  | reg r => have := ok.reg r; simp only [val, hi]; omega
  | base r => have := ok.base r; simp only [val, hi]; omega
  | byte j o => exact ok.byte j o
  | cons c a r iha ihr => exact Nat.add_le_add (Nat.mul_le_mul_left c iha) ihr
  | shr p k ih => exact Nat.div_le_div_right ih
  | bin t a b _ _ =>
    have h := binop_lt t (Nat.mod_lt (a.val ρ) (show 0 < 4294967296 by decide))
      (Nat.mod_lt (b.val ρ) (show 0 < 4294967296 by decide))
    simp only [val, hi]
    split
    next z =>
      rw [Nat.beq_eq] at z
      subst z
      change (if _ < _ then 1 else 0) ≤ 1
      split <;> decide
    · omega

/-! Canonical exact shift. -/

def shrAtom (n : Nat) (z : E) : E :=
  match z with
  | nil => nil
  | cons c a r =>
    if Nat.beq n 0 then cons c a r else
    match c, a, r with
    | 1, shr q m, nil => cons 1 (shr q (m + n)) nil
    | _, _, _ => cons 1 (shr (cons c a r) n) nil
  | e => cons 1 (shr e n) nil

theorem val_shrAtom (ρ : Env) (n : Nat) (z : E) :
    (shrAtom n z).val ρ = z.val ρ / 2^n := by
  unfold shrAtom
  split
  · simp [val]
  · split
    next h => rw [Nat.beq_eq] at h; subst h; simp
    split
    · simp only [val, Nat.one_mul, Nat.add_zero, Nat.pow_add, Nat.div_div_eq_div_mul]
    · simp only [val, Nat.one_mul, Nat.add_zero]
  · simp only [val, Nat.one_mul, Nat.add_zero]

/-- Drop the part of `a` below `2^j` when it cannot carry, for the largest j. -/
def shrLow (cap : Nat → Nat → Nat) (a : E) (k : Nat) : Nat → E
  | 0 => shrAtom k a
  | j+1 =>
    if Nat.blt ((rem (2^(j+1)) a).hi cap) (2^(j+1)) then
      if Nat.ble (j+1) k then shrAtom (k - (j+1)) (quo (2^(j+1)) a) else shrAtom k a
    else shrLow cap a k j

theorem val_shrLow {cap : Nat → Nat → Nat} {ρ : Env} (ok : ρ.Ok cap) (a : E) (k j : Nat) :
    (shrLow cap a k j).val ρ = a.val ρ / 2^k := by
  induction j with
  | zero => exact val_shrAtom ..
  | succ j ih =>
    unfold shrLow
    split
    next h =>
      split
      next le =>
        rw [Nat.blt_eq] at h
        rw [Nat.ble_eq] at le
        have small := Nat.lt_of_le_of_lt (val_le ok (rem (2^(j+1)) a)) h
        rw [val_shrAtom]
        have e := quo_rem ρ (2^(j+1)) a
        have p : 2^k = 2^(j+1) * 2^(k-(j+1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [p, ← Nat.div_div_eq_div_mul]
        congr 1
        rw [e, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt small]
        rfl
      · exact val_shrAtom ..
    · exact ih

/-- Exact quotient of the polynomial by 2^k. -/
def shift (cap : Nat → Nat → Nat) (p : E) (k : Nat) : E :=
  addX (quo (2^k) p) (shrLow cap (rem (2^k) p) k k)

theorem val_shift {cap : Nat → Nat → Nat} {ρ : Env} (ok : ρ.Ok cap) (p : E) (k : Nat) :
    (shift cap p k).val ρ = p.val ρ / 2^k := by
  rw [shift, val_addX, val_shrLow ok, quo_rem ρ (2^k) p, Nat.mul_add_div (Nat.two_pow_pos _)]

/-! Force full evaluation, so that the kernel never repeats a computation that
is hidden in a stored term. -/

end E

def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m+1 => k (Nat.succ m)

theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

def E.force {β : Type} : E → (E → β) → β
  | .nil, k => k .nil
  | .one, k => k .one
  | .reg r, k => forceNat r fun r => k (.reg r)
  | .base r, k => forceNat r fun r => k (.base r)
  | .byte j o, k => forceNat j fun j => forceNat o fun o => k (.byte j o)
  | .shr p n, k => p.force fun p => forceNat n fun n => k (.shr p n)
  | .bin t a b, k => forceNat t fun t => a.force fun a => b.force fun b => k (.bin t a b)
  | .cons c a r, k => forceNat c fun c => a.force fun a => r.force fun r => k (.cons c a r)

theorem E.force_eq {β : Type} (e : E) (k : E → β) : e.force k = k e := by
  induction e generalizing k with
  | _ => simp only [E.force, forceNat_eq, *]

end VerifiedOpt
