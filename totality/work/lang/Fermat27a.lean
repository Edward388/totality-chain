/-
  lang/Fermat27a — T43, cycle 271: modularity check for the Fermat cubic (the curve 27a, conductor 27).

  f = η(3z)²η(9z)² = q Π_{n≥1} (1 − q^{3n})² (1 − q^{9n})², the weight-2 newform of level 27.
  For every prime p < 200, p ≠ 3, the coefficient of q^p equals p + 1 − #X(𝔽_p) for the projective Fermat cubic
  X : x³ + y³ = z³ (affine points of x³ + y³ = 1 plus the points [x : 1 : 0] with x³ = −1):
      modular_27a     checked by evaluation (rfl), as ESChain.modular_check_fast does for 11a.
  Together with FermatCubic / CubicTwistCount (#X = p + 1 + Tr J for p ≡ 1 mod 3), this identifies the coefficients of f with
  −Tr J at those primes.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import ESChain

namespace Fermat27a

open FTAChain FrobChain QRChain ESChain

def affF (p : Nat) : Nat := sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq ((x * x * x + y * y * y) % p) (1 % p))))
def infF (p : Nat) : Nat := sumTo p (fun x => b2n (Nat.beq ((x * x * x + 1) % p) 0))

/-- a_p = p + 1 − #X(𝔽_p). -/
def apF (p : Nat) : Int := Int.ofNat (p + 1) - Int.ofNat (affF p + infF p)

def prod3 : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prod3 n (mul1m (3 * (n + 1)) (mul1m (3 * (n + 1)) l))
def prod9 : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prod9 n (mul1m (9 * (n + 1)) (mul1m (9 * (n + 1)) l))

/-- coefficients of q⁰ … q^{N−1} of Π (1 − q^{3n})²(1 − q^{9n})². -/
def eta27 (N : Nat) : List Int := prod9 N (prod3 N (oneS N))

def coef27 (p : Nat) : Int := nth (eta27 200) (p - 1)

def primes200' : List Nat :=
  [2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **Modularity of the Fermat cubic, checked at every prime p < 200, p ≠ 3.** -/
theorem modular_27a : primes200'.map coef27 = primes200'.map apF := by rfl

end Fermat27a

#print axioms Fermat27a.modular_27a
