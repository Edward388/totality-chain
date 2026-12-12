/-
  hodge/NegOrth.lean — T41 (goal G529b, piece a, step 2): orthogonality of the negacyclic eigenvectors of
  hodge/NegEigen, over a commutative ring with no zero divisors. For ζ, η with ζ^q = η^q = −1:
    geo        (1 − x)·Σ_{i<n} x^i = 1 − x^n
    pw_mul     (xy)^n = x^n·y^n
    prod_roots ζ^q = η^q = −1 ⇒ (ζη)^q = 1
    neg_orth   1 − ζη ≠ 0 ⇒ Σ_{i<q} (ζη)^i = 0,
    geo_neg    ζ^q = −1 ⇒ (1 − ζ)·Σ_{i<q} ζ^i = 2,
  so the vectors (ζ^i) for the q roots of −1 are nonzero and pairwise orthogonal against (η^{−i}) — the character
  basis that diagonalises the Maillet matrix. Lean 4 core plus hodge/NegEigen.
-/
import hodge.NegEigen

namespace NegOrth
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem geo (x : R) : ∀ n, K.mul (K.add K.one (K.neg x)) (sumN K (fun i => pw K x i) n) = K.add K.one (K.neg (pw K x n))
  | 0 => by show K.mul (K.add K.one (K.neg x)) K.zero = K.add K.one (K.neg K.one); lib_ring
  | n + 1 => by
    show K.mul (K.add K.one (K.neg x)) (K.add (sumN K (fun i => pw K x i) n) (pw K x n))
      = K.add K.one (K.neg (K.mul (pw K x n) x))
    have ih := geo x n
    have e : K.mul (K.add K.one (K.neg x)) (K.add (sumN K (fun i => pw K x i) n) (pw K x n))
        = K.add (K.mul (K.add K.one (K.neg x)) (sumN K (fun i => pw K x i) n))
            (K.mul (K.add K.one (K.neg x)) (pw K x n)) := by
      generalize sumN K (fun i => pw K x i) n = S
      generalize pw K x n = P
      lib_ring
    rw [e, ih]
    generalize pw K x n = P
    lib_ring

theorem pw_mul (x y : R) : ∀ n, pw K (K.mul x y) n = K.mul (pw K x n) (pw K y n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul x y) n) (K.mul x y) = K.mul (K.mul (pw K x n) x) (K.mul (pw K y n) y)
    rw [pw_mul x y n]
    generalize pw K x n = P
    generalize pw K y n = Q
    lib_ring

theorem prod_roots (q : Nat) (z w : R) (hz : pw K z q = K.neg K.one) (hw : pw K w q = K.neg K.one) :
    pw K (K.mul z w) q = K.one := by
  rw [pw_mul K z w q, hz, hw]; lib_ring

/-- **Orthogonality**: ζ^q = η^q = −1, ζη ≠ 1, no zero divisors ⇒ Σ_{i<q} (ζη)^i = 0. -/
theorem neg_orth (noZD : ∀ x y : R, K.mul x y = K.zero → x = K.zero ∨ y = K.zero)
    (q : Nat) (z w : R) (hz : pw K z q = K.neg K.one) (hw : pw K w q = K.neg K.one)
    (hne : K.add K.one (K.neg (K.mul z w)) ≠ K.zero) :
    sumN K (fun i => pw K (K.mul z w) i) q = K.zero := by
  have g := geo K (K.mul z w) q
  rw [prod_roots K q z w hz hw] at g
  have g0 : K.mul (K.add K.one (K.neg (K.mul z w))) (sumN K (fun i => pw K (K.mul z w) i) q) = K.zero := by
    rw [g]; lib_ring
  cases noZD _ _ g0 with
  | inl h => exact absurd h hne
  | inr h => exact h

/-- **Nonzero eigenvector**: ζ^q = −1 ⇒ (1 − ζ)·Σ_{i<q} ζ^i = 2. -/
theorem geo_neg (q : Nat) (z : R) (hz : pw K z q = K.neg K.one) :
    K.mul (K.add K.one (K.neg z)) (sumN K (fun i => pw K z i) q) = K.add K.one K.one := by
  rw [geo K z q, hz]; lib_ring

end Gen
end NegOrth

#print axioms NegOrth.geo
#print axioms NegOrth.pw_mul
#print axioms NegOrth.prod_roots
#print axioms NegOrth.neg_orth
#print axioms NegOrth.geo_neg
