/-! Reference specifications. Plain arithmetic on natural numbers, with no
machine, compiler or checker imports. -/
namespace VerifiedOpt.Spec

/-- Mean of two numbers, rounded down. The sum is not truncated. -/
def mean2 (a b : Nat) : Nat := (a + b) / 2

/-- `h[0]*x(i) + h[1]*x(i+1) + ...` -/
def dot : List Nat → (Nat → Nat) → Nat → Nat
  | [], _, _ => 0
  | c :: h, x, i => c * x i + dot h x (i+1)

/-- Fixed-point FIR filter: output `n` is the weighted window at `n`, divided
by `2^k` and rounded down. -/
def fir (h : List Nat) (k : Nat) (x : Nat → Nat) (n : Nat) : Nat := dot h x n / 2^k

/-- Mean of 16 samples, rounded down. -/
def mean16 (x : Nat → Nat) : Nat := fir (List.replicate 16 1) 4 x 0

end VerifiedOpt.Spec
