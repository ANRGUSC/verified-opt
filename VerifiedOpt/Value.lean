import VerifiedOpt.Expr

/-! Symbolic 32-bit words and the operations of RV32IM on them. Every operation
comes with a theorem that relates it to the arithmetic used by the machine. -/
namespace VerifiedOpt

/-- The word `p` modulo 2^32, known to be at most `hi`. -/
structure V where
  p : E
  hi : Nat

def V.Holds (ρ : Env) (v : V) (x : Nat) : Prop :=
  x = v.p.val ρ % 4294967296 ∧ x ≤ v.hi

theorem V.Holds.lt {ρ : Env} {v : V} {x : Nat} (h : v.Holds ρ x) : x < 4294967296 := by
  have := h.1; omega

def lo (a b : Nat) : Nat := if Nat.ble a b then a else b

theorem le_lo {a b x : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ lo a b := by
  unfold lo; split <;> assumption

abbrev Caps := Nat → Nat → Nat

def mk (cap : Caps) (p : E) (h : Nat) : V :=
  p.force fun p => ⟨p, lo h (lo (p.hi cap) 4294967295)⟩

section
variable {cap : Caps} {ρ : Env} {a b : V} {x y : Nat}

theorem mk_ok (ok : ρ.Ok cap) {p : E} {h : Nat}
    (hx : x = p.val ρ % 4294967296) (hh : x ≤ h) : (mk cap p h).Holds ρ x := by
  simp only [mk, E.force_eq]
  have := E.val_le ok p
  have := Nat.mod_le (p.val ρ) 4294967296
  exact ⟨hx, le_lo hh (le_lo (by omega) (by omega))⟩

def const (n : Nat) : V :=
  forceNat n fun n => if Nat.beq n 0 then ⟨.nil, 0⟩ else ⟨.cons n .one .nil, n⟩

theorem const_ok {n : Nat} (h : n < 4294967296) : (const n).Holds ρ n := by
  simp only [const, forceNat_eq]
  split
  next z => rw [Nat.beq_eq] at z; subst z; exact ⟨rfl, Nat.le_refl _⟩
  · exact ⟨by simp only [E.val]; omega, Nat.le_refl _⟩

def V.lit (v : V) : Option Nat :=
  match v.p with
  | .nil => some 0
  | .cons c .one .nil => some (c % 4294967296)
  | _ => none

theorem lit_ok {n : Nat} (h : a.lit = some n) (ha : a.Holds ρ x) : x = n := by
  have e := ha.1
  unfold V.lit at h
  split at h
  next q => rw [q] at e; cases h; simpa [E.val] using e
  next c q => rw [q] at e; cases h; simp only [E.val] at e; omega
  · contradiction

theorem xor_split (a b : Nat) : a ^^^ b = (a % 2 + b % 2) % 2 + 2 * ((a / 2) ^^^ (b / 2)) := by
  have h1 := Nat.xor_div_two_pow (a := a) (b := b) (n := 1)
  have h2 := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
  simp only [Nat.pow_one] at h1 h2
  rw [← h1]
  have h3 : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
    rw [h2]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> rfl
  omega

theorem and_split (a b : Nat) : a &&& b = (a % 2) * (b % 2) + 2 * ((a / 2) &&& (b / 2)) := by
  have h1 := Nat.and_div_two (a := a) (b := b)
  have h2 := Nat.and_mod_two_eq_one (a := a) (b := b)
  rw [← h1]
  have h3 : (a &&& b) % 2 = (a % 2) * (b % 2) := by
    clear h1
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc | hc <;> simp_all
  omega

/-- Addition as carry-free sum plus twice the common bits. -/
theorem add_eq_xor_and (x y : Nat) : x + y = (x ^^^ y) + 2 * (x &&& y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x = 0
    · subst h; simp
    · have e := ih (x/2) (by omega) (y/2)
      rw [xor_split x y, and_split x y]
      rcases Nat.mod_two_eq_zero_or_one x with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one y with hb | hb <;> rw [ha, hb] <;> omega

/-- Recognise `(u & v) + ((u ^ v) >> 1)` as the exact mean `(u + v) >> 1`. -/
def average (cap : Caps) : E → E → Option E
  | .cons c (.bin t u v) .nil, .cons d (.shr (.cons e (.bin t' u' v') .nil) k) .nil =>
    if Nat.beq c 1 && (Nat.beq d 1 && (Nat.beq e 1 && (Nat.beq t 0 && (Nat.beq t' 4 &&
        (Nat.beq k 1 && (E.eqb u u' && (E.eqb v v' && (Nat.ble (u.hi cap) 4294967295 &&
        Nat.ble (v.hi cap) 4294967295)))))))) then
      some ((u.addX v).shift cap 1)
    else none
  | _, _ => none

theorem average_ok (ok : ρ.Ok cap) {p q r : E} (h : average cap p q = some r) :
    r.val ρ = p.val ρ + q.val ρ := by
  unfold average at h
  split at h
  next c t u v d e t' u' v' k =>
    split at h
    next g =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at g
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, e1, e2, b1, b2⟩ := g
      cases h
      have e1 := E.eqb_sound _ _ e1
      have e2 := E.eqb_sound _ _ e2
      subst e1; subst e2
      have l1 := E.val_le ok u
      have l2 := E.val_le ok v
      rw [E.val_shift ok, E.val_addX]
      simp only [E.val, Nat.one_mul, Nat.add_zero, Nat.pow_one]
      rw [Nat.mod_eq_of_lt (show u.val ρ < 4294967296 by omega),
        Nat.mod_eq_of_lt (show v.val ρ < 4294967296 by omega), add_eq_xor_and (u.val ρ) (v.val ρ)]
      change _ = (u.val ρ &&& v.val ρ) + (u.val ρ ^^^ v.val ρ) / 2
      omega
    · contradiction
  · contradiction

def sum (cap : Caps) (p q : E) : E :=
  match average cap p q with
  | some r => r
  | none =>
    match average cap q p with
    | some r => r
    | none => p.add q

theorem val_sum (ok : ρ.Ok cap) (p q : E) :
    (sum cap p q).val ρ % 4294967296 = (p.val ρ + q.val ρ) % 4294967296 := by
  unfold sum
  split
  next h => rw [average_ok ok h]
  · split
    next h => rw [average_ok ok h, Nat.add_comm]
    · exact E.val_add ..

def addV (cap : Caps) (a b : V) : V := mk cap (sum cap a.p b.p) (a.hi + b.hi)

theorem addV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (addV cap a b).Holds ρ ((x + y) % 4294967296) := by
  have := ha.1; have := ha.2; have := hb.1; have := hb.2
  exact mk_ok ok (by rw [val_sum ok]; omega) (by omega)

def neg (p : E) : E := p.smul 4294967295

theorem val_neg (p : E) :
    (neg p).val ρ % 4294967296 = 4294967295 * p.val ρ % 4294967296 := E.val_smul ..

def subV (cap : Caps) (a b : V) : V := mk cap (a.p.add (neg b.p)) 4294967295

theorem subV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (subV cap a b).Holds ρ ((x + 4294967296 - y) % 4294967296) := by
  have := ha.1; have := hb.1
  have := val_neg (ρ := ρ) b.p
  exact mk_ok ok (by rw [E.val_add]; omega) (by omega)

def atomV (cap : Caps) (tag : Nat) (a b : V) (h : Nat) : V :=
  if Nat.beq tag 2 || Nat.ble a.p.key b.p.key then mk cap (.cons 1 (.bin tag a.p b.p) .nil) h
  else mk cap (.cons 1 (.bin tag b.p a.p) .nil) h

theorem atomV_ok (ok : ρ.Ok cap) (tag : Nat) {h : Nat}
    (comm : tag ≠ 2 → binop tag x y = binop tag y x)
    (ha : a.Holds ρ x) (hb : b.Holds ρ y) (hh : binop tag x y ≤ h) :
    (atomV cap tag a b h).Holds ρ (binop tag x y) := by
  have lt := binop_lt tag ha.lt hb.lt
  unfold atomV
  split
  · exact mk_ok ok (by
      simp only [E.val]
      rw [← ha.1, ← hb.1]; omega) hh
  next n =>
    have t : tag ≠ 2 := by
      intro e; subst e; exact n rfl
    exact mk_ok ok (by
      simp only [E.val]
      rw [← ha.1, ← hb.1, ← comm t]; omega) hh

def mulV (cap : Caps) (a b : V) : V :=
  match a.lit with
  | some n => mk cap (b.p.smul n) (n * b.hi)
  | none =>
    match b.lit with
    | some n => mk cap (a.p.smul n) (n * a.hi)
    | none => atomV cap 1 a b (a.hi * b.hi)

theorem mulV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (mulV cap a b).Holds ρ (x * y % 4294967296) := by
  have key : ∀ (n : Nat) {v : V} {z : Nat}, v.Holds ρ z →
      (mk cap (v.p.smul n) (n * v.hi)).Holds ρ (n * z % 4294967296) := by
    intro n v z hz
    refine mk_ok ok ?_ (Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_left n hz.2))
    rw [E.val_smul, hz.1, Nat.mul_mod_mod]
  unfold mulV
  split
  next n h => rw [lit_ok h ha]; exact key n hb
  · split
    next n h => rw [lit_ok h hb, Nat.mul_comm x n]; exact key n ha
    · exact atomV_ok (y := y) ok 1 (fun _ => by
        change x * y % 4294967296 = y * x % 4294967296; rw [Nat.mul_comm]) ha hb
        (Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul ha.2 hb.2))

def shlV (cap : Caps) (a : V) (k : Nat) : V := mk cap (a.p.smul (2^k)) (a.hi * 2^k)

theorem shlV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (k : Nat) :
    (shlV cap a k).Holds ρ (x * 2^k % 4294967296) := by
  refine mk_ok ok ?_ (Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul_right _ ha.2))
  rw [E.val_smul, ha.1, Nat.mod_mul_mod, Nat.mul_comm]

def shrV (cap : Caps) (a : V) (k : Nat) : V :=
  if Nat.beq k 0 then a
  else if Nat.ble 32 k then const 0
  else mk cap ((a.p.shift cap k).add ((a.p.shift cap 32).smul (4294967296 - 2^(32-k)))) (a.hi / 2^k)

theorem shrV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (k : Nat) :
    (shrV cap a k).Holds ρ (x / 2^k) := by
  unfold shrV
  split
  next z => rw [Nat.beq_eq] at z; subst z; simpa using ha
  split
  next big =>
    rw [Nat.ble_eq] at big
    have : x / 2^k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha.lt
      (Nat.pow_le_pow_right (n := 2) (by decide) big))
    rw [this]; exact const_ok (by decide)
  next n0 nbig =>
    rw [Nat.ble_eq] at nbig
    refine mk_ok ok ?_ (Nat.div_le_div_right ha.2)
    have pw : 2^k * 2^(32-k) = 4294967296 := by
      rw [← Nat.pow_add, show k + (32-k) = 32 by omega]
    have tle : 2^(32-k) ≤ 4294967296 := by
      rw [← pw]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have e1 : a.p.val ρ / 2^k = 2^(32-k) * (a.p.val ρ / 4294967296) + x / 2^k := by
      have e := Nat.div_add_mod (a.p.val ρ) 4294967296
      rw [← ha.1] at e
      conv => lhs; rw [← e, ← pw, Nat.mul_assoc]
      rw [Nat.mul_add_div (Nat.two_pow_pos _), pw]
    have e2 : (4294967296 - 2^(32-k)) * (a.p.val ρ / 4294967296)
        + 2^(32-k) * (a.p.val ρ / 4294967296) = 4294967296 * (a.p.val ρ / 4294967296) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel tle]
    have e3 := E.val_smul ρ (4294967296 - 2^(32-k)) (a.p.shift cap 32)
    rw [E.val_shift ok, show 2^32 = 4294967296 from rfl] at e3
    have lt : x / 2^k < 4294967296 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha.lt
    rw [E.val_add, E.val_shift ok, e1]
    generalize x / 2^k = d at lt ⊢
    omega

def lowV (cap : Caps) (a : V) (n : Nat) : V :=
  if Nat.blt a.hi (2^n) || Nat.ble 32 n then a
  else mk cap (a.p.add ((a.p.shift cap n).smul (4294967296 - 2^n))) (2^n - 1)

theorem lowV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (n : Nat) :
    (lowV cap a n).Holds ρ (x % 2^n) := by
  have pos := Nat.two_pow_pos n
  unfold lowV
  split
  next h =>
    have : x < 2^n := by
      simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      rcases h with h | h
      · exact Nat.lt_of_le_of_lt ha.2 h
      · exact Nat.lt_of_lt_of_le ha.lt (Nat.pow_le_pow_right (n := 2) (by decide) h)
    rw [Nat.mod_eq_of_lt this]; exact ha
  next h =>
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, not_or] at h
    have small := Nat.mod_lt x pos
    refine mk_ok ok ?_ (by omega)
    have pw : 2^n * 2^(32-n) = 4294967296 := by
      rw [← Nat.pow_add, show n + (32-n) = 32 by omega]
    have tle : 2^n ≤ 4294967296 := by
      rw [← pw]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have e0 : x % 2^n = a.p.val ρ % 2^n := by
      rw [ha.1]; exact Nat.mod_mod_of_dvd _ ⟨_, pw.symm⟩
    have e1 := Nat.div_add_mod (a.p.val ρ) (2^n)
    have e2 : (4294967296 - 2^n) * (a.p.val ρ / 2^n) + 2^n * (a.p.val ρ / 2^n)
        = 4294967296 * (a.p.val ρ / 2^n) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel tle]
    have e3 := E.val_smul ρ (4294967296 - 2^n) (a.p.shift cap n)
    rw [E.val_shift ok] at e3
    rw [E.val_add, e0]
    omega

/-! Bitwise AND with a constant is a sum over runs of one bits. -/

def runs (cap : Caps) (p : E) (m : Nat) : Nat → Nat → Bool → E
  | 0, _, _ => .nil
  | f+1, i, prev =>
    if Nat.beq (m / 2^i % 2) 1 then
      if prev then runs cap p m f (i+1) true
      else ((p.shift cap i).smul (2^i)).addX (runs cap p m f (i+1) true)
    else
      if prev then ((p.shift cap i).smul (4294967296 - 2^i)).addX (runs cap p m f (i+1) false)
      else runs cap p m f (i+1) false

theorem runs_ok (ok : ρ.Ok cap) (p : E) (m : Nat) (hm : m < 4294967296) :
    ∀ f i prev, i + f = 32 →
    ((runs cap p m f i prev).val ρ + (if prev then 2^i * (p.val ρ / 2^i) else 0)) % 4294967296
      = 2^i * ((p.val ρ / 2^i) &&& (m / 2^i)) % 4294967296 := by
  intro f
  induction f with
  | zero =>
    intro i prev hi
    have : i = 32 := by omega
    subst this
    rw [show m / 2^32 = 0 from Nat.div_eq_of_lt hm, Nat.and_zero]
    simp only [runs, E.val]
    split <;> omega
  | succ f ih =>
    intro i prev hi
    have ihT := ih (i+1) true (by omega)
    have ihF := ih (i+1) false (by omega)
    have half : ∀ z, z / 2^(i+1) = z / 2^i / 2 := by
      intro z; rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have dbl : ∀ z, 2^(i+1) * z = 2 * (2^i * z) := by
      intro z; rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc]
    simp only [half, dbl, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ihT ihF
    have tle : 2^i ≤ 4294967296 :=
      Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 32 by omega)
    have s1 := E.val_smul ρ (2^i) (p.shift cap i)
    have s2 := E.val_smul ρ (4294967296 - 2^i) (p.shift cap i)
    rw [E.val_shift ok] at s1 s2
    have e2 : (4294967296 - 2^i) * (p.val ρ / 2^i) + 2^i * (p.val ρ / 2^i)
        = 4294967296 * (p.val ρ / 2^i) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel tle]
    have odd : 2^i * (p.val ρ / 2^i) =
        2 * (2^i * (p.val ρ / 2^i / 2)) + 2^i * (p.val ρ / 2^i % 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^i), Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]
    have sp : 2^i * ((p.val ρ / 2^i) &&& (m / 2^i)) =
        2^i * (p.val ρ / 2^i % 2) * (m / 2^i % 2)
          + 2 * (2^i * ((p.val ρ / 2^i / 2) &&& (m / 2^i / 2))) := by
      rw [and_split, Nat.mul_add, Nat.mul_assoc]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm (2^i) 2, Nat.mul_assoc]
    rw [sp]
    unfold runs
    split
    next h =>
      rw [Nat.beq_eq] at h
      rw [h, Nat.mul_one]
      cases prev <;>
        simp only [Bool.false_eq_true, ↓reduceIte, E.val_addX, Nat.add_zero] <;> omega
    next h =>
      rw [Nat.beq_eq] at h
      rw [show m / 2^i % 2 = 0 by omega, Nat.mul_zero, Nat.zero_add]
      cases prev <;>
        simp only [Bool.false_eq_true, ↓reduceIte, E.val_addX, Nat.add_zero] <;> omega

def maskV (cap : Caps) (a : V) (m : Nat) : V :=
  mk cap (E.reduce (runs cap a.p m 32 0 false)) (lo a.hi m)

theorem maskV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) {m : Nat} (hm : m < 4294967296) :
    (maskV cap a m).Holds ρ (x &&& m) := by
  refine mk_ok ok ?_ (le_lo (Nat.le_trans Nat.and_le_left ha.2) Nat.and_le_right)
  have h := runs_ok ok a.p m hm 32 0 false rfl
  simp only [Nat.pow_zero, Nat.div_one, Nat.one_mul, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero] at h
  rw [E.val_reduce, h, ha.1]
  have e := Nat.and_mod_two_pow (a := a.p.val ρ) (b := m) (n := 32)
  rw [show 2^32 = 4294967296 from rfl, Nat.mod_eq_of_lt hm] at e
  exact e.symm

def andV (cap : Caps) (a b : V) : V :=
  match b.lit with
  | some m => maskV cap a m
  | none =>
    match a.lit with
    | some m => maskV cap b m
    | none => atomV cap 0 a b (lo a.hi b.hi)

theorem andV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (andV cap a b).Holds ρ (x &&& y) := by
  unfold andV
  split
  next m h => have := hb.lt; rw [lit_ok h hb] at this ⊢; exact maskV_ok ok ha this
  · split
    next m h =>
      have := ha.lt
      rw [lit_ok h ha] at this ⊢
      rw [Nat.and_comm]; exact maskV_ok ok hb this
    · exact atomV_ok (y := y) ok 0 (fun _ => Nat.and_comm ..) ha hb
        (le_lo (Nat.le_trans Nat.and_le_left ha.2) (Nat.le_trans Nat.and_le_right hb.2))

def isNil : E → Bool
  | .nil => true
  | _ => false

/-- `a` lies strictly below the lowest bit that `b` can set. -/
def below (a b : V) : Bool :=
  let k := Nat.log2 a.hi + 1
  Nat.ble k 32 && Nat.blt a.hi (2^k) && isNil (b.p.rem (2^k))

theorem below_ok (h : below a b = true) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    y ||| x = y + x := by
  unfold below at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨kle, hlt⟩, hnil⟩ := h
  generalize Nat.log2 a.hi + 1 = k at *
  have e := E.quo_rem ρ (2^k) b.p
  have z : (b.p.rem (2^k)).val ρ = 0 := by
    cases q : b.p.rem (2^k) <;> simp_all [isNil, E.val]
  have pw : 4294967296 = 2^k * 2^(32-k) := by
    rw [← Nat.pow_add, show k + (32-k) = 32 by omega]
  have hy := hb.1
  rw [e, z, Nat.add_zero, pw, Nat.mul_mod_mul_left] at hy
  rw [hy]
  exact (Nat.two_pow_add_eq_or_of_lt (Nat.lt_of_le_of_lt ha.2 hlt) _).symm

def orV (cap : Caps) (a b : V) : V :=
  if isNil a.p then b
  else if isNil b.p then a
  else if below a b || below b a then addV cap a b
  else atomV cap 3 a b 4294967295

theorem isNil_ok (h : isNil a.p = true) (ha : a.Holds ρ x) : x = 0 := by
  have e := ha.1
  cases q : a.p <;> simp_all [isNil, E.val]

theorem orV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (orV cap a b).Holds ρ (x ||| y) := by
  have lt : x ||| y < 4294967296 := Nat.or_lt_two_pow (n := 32) ha.lt hb.lt
  unfold orV
  split
  next h => rw [isNil_ok h ha, Nat.zero_or]; exact hb
  split
  next h => rw [isNil_ok h hb, Nat.or_zero]; exact ha
  split
  next h =>
    have e : x ||| y = x + y := by
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.or_comm, below_ok h ha hb, Nat.add_comm]
      · exact below_ok h hb ha
    have r := addV_ok ok ha hb
    rw [← e, Nat.mod_eq_of_lt lt] at r
    exact r
  · exact atomV_ok (y := y) ok 3 (fun _ => Nat.or_comm ..) ha hb 
      (show x ||| y ≤ 4294967295 by omega)

def xorV (cap : Caps) (a b : V) : V :=
  if isNil a.p then b
  else if isNil b.p then a
  else atomV cap 4 a b 4294967295

theorem xorV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (xorV cap a b).Holds ρ (x ^^^ y) := by
  have lt : x ^^^ y < 4294967296 := Nat.xor_lt_two_pow (n := 32) ha.lt hb.lt
  unfold xorV
  split
  next h => rw [isNil_ok h ha, Nat.zero_xor]; exact hb
  split
  next h => rw [isNil_ok h hb, Nat.xor_zero]; exact ha
  · exact atomV_ok (y := y) ok 4 (fun _ => Nat.xor_comm ..) ha hb 
      (show x ^^^ y ≤ 4294967295 by omega)

/-- Unsigned comparison. The carry of `b + r` is recognised as a quotient. -/
def ltuV (cap : Caps) (a b : V) : V :=
  match a.lit, b.lit with
  | some m, some n => if Nat.blt m n then const 1 else const 0
  | _, _ =>
    let r := a.p.add (neg b.p)
    if Nat.ble (r.hi cap) 4294967295 && Nat.ble (b.p.hi cap) 4294967295 then
      mk cap ((b.p.addX r).shift cap 32) 1
    else atomV cap 2 a b 1

theorem ltuV_ok (ok : ρ.Ok cap) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (ltuV cap a b).Holds ρ (if x < y then 1 else 0) := by
  unfold ltuV
  split
  next m n h1 h2 =>
    rw [lit_ok h1 ha, lit_ok h2 hb]
    simp only [Nat.blt_eq]
    split <;> exact const_ok (by decide)
  · simp only []
    split
    next h =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      have r1 := E.val_le ok (a.p.add (neg b.p))
      have b1 := E.val_le ok b.p
      have e := E.val_add ρ a.p (neg b.p)
      have n := val_neg (ρ := ρ) b.p
      have := ha.1; have := hb.1
      refine mk_ok ok ?_ (by split <;> decide)
      rw [E.val_shift ok, E.val_addX, show 2^32 = 4294967296 from rfl]
      split <;> omega
    · exact atomV_ok (y := y) ok 2 (fun h => absurd rfl h) ha hb
        (show (if x < y then 1 else 0) ≤ 1 by split <;> decide)

/-- A positive constant term. -/
def hasOne : E → Bool
  | .cons c .one _ => Nat.ble 1 c
  | .cons _ _ r => hasOne r
  | _ => false

theorem hasOne_ok {p : E} (h : hasOne p = true) : 1 ≤ p.val ρ := by
  induction p with
  | cons c a r _ ih =>
    cases a with
    | one => simp only [hasOne, Nat.ble_eq] at h; simp only [E.val]; omega
    | _ => have := ih h; simp only [E.val] at this ⊢; omega
  | _ => contradiction

/-- Decide equality of two words from their difference. -/
def eqV (cap : Caps) (a b : V) : Option Bool :=
  let d := a.p.add (neg b.p)
  if isNil d then some true
  else if hasOne d && Nat.ble (d.hi cap) 4294967295 then some false
  else none

theorem eqV_ok (ok : ρ.Ok cap) {t : Bool} (h : eqV cap a b = some t)
    (ha : a.Holds ρ x) (hb : b.Holds ρ y) : (x = y) ↔ t = true := by
  have e := E.val_add ρ a.p (neg b.p)
  have n := val_neg (ρ := ρ) b.p
  have := ha.1; have := hb.1
  simp only [eqV] at h
  split at h
  next q =>
    have z : (a.p.add (neg b.p)).val ρ = 0 := by
      cases r : a.p.add (neg b.p) <;> simp_all [isNil, E.val]
    rw [z] at e; cases h; simp; omega
  · split at h
    next q =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at q
      have l := hasOne_ok (ρ := ρ) q.1
      have u := E.val_le ok (a.p.add (neg b.p))
      cases h; simp; omega
    · contradiction

/-- Decide an unsigned comparison from constants and bounds. -/
def ltuB (a b : V) : Option Bool :=
  match a.lit, b.lit with
  | some m, some n => some (Nat.blt m n)
  | none, some n => if Nat.blt a.hi n then some true else none
  | some m, none => if Nat.ble b.hi m then some false else none
  | none, none => none

theorem ltuB_ok {t : Bool} (h : ltuB a b = some t) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (x < y) ↔ t = true := by
  have ea := ha.2; have eb := hb.2
  unfold ltuB at h
  split at h
  next m n h1 h2 => rw [lit_ok h1 ha, lit_ok h2 hb]; cases h; simp
  next n h1 h2 =>
    split at h
    next q => rw [Nat.blt_eq] at q; have := lit_ok h2 hb; cases h; simp; omega
    · contradiction
  next m h1 h2 =>
    split at h
    next q => rw [Nat.ble_eq] at q; have := lit_ok h1 ha; cases h; simp; omega
    · contradiction
  · contradiction

/-- Signed comparison of constants, or of words that are both nonnegative. -/
def ltsB (a b : V) : Option Bool :=
  match a.lit, b.lit with
  | some m, some n => some (decide (Machine.RiscV.signed32 m < Machine.RiscV.signed32 n))
  | _, _ => if Nat.blt a.hi 2147483648 && Nat.blt b.hi 2147483648 then ltuB a b else none

theorem ltsB_ok {t : Bool} (h : ltsB a b = some t) (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (Machine.RiscV.signed32 x < Machine.RiscV.signed32 y) ↔ t = true := by
  unfold ltsB at h
  split at h
  next m n h1 h2 => rw [lit_ok h1 ha, lit_ok h2 hb]; cases h; simp
  · split at h
    next q =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at q
      rw [← ltuB_ok h ha hb,
        RV2Lean.Stride.positive_signed (Nat.lt_of_le_of_lt ha.2 q.1),
        RV2Lean.Stride.positive_signed (Nat.lt_of_le_of_lt hb.2 q.2)]
      exact Int.ofNat_lt
    · contradiction

end
end VerifiedOpt
