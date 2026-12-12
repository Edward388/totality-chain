/-
  ns/RiemannCauchySq.lean — T37 cycle 1894 (goal G860d2c): Riemann sums converge under a squared budget, matching
  the step-size estimate (squared distances O(2^{−j})):
    sq_of_close        |x − y| ≤ b  ⇒  (x − y)² ≤ b²
    riemann_cauchy_sq  local cell bounds ε_j, δ_j as in RiemannCauchy, with B_j = Σ_{k<n_j} h'_j(ε_j + δ_j) ≥ 0
                       and B_j² ≤ D·hʲ (2h = 1)  ⇒  j ↦ S_j is Cauchy (RiemannStep + RealSqrtRate.cauchy_sq)
  Lean 4 core plus ns/RealSqrtRate, ns/RiemannCauchy.
-/
import ns.RealSqrtRate
import ns.RiemannCauchy

namespace RiemannCauchySq
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch EnstGronwall DyadicLarge
  RiemannStep RealLinear RealSqrtRate

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sq_of_close (b x y : R) (c : Close K (posO K O) b x y) :
    Le K O.toCone (K.mul (sub K x y) (sub K x y)) (K.mul b b) := by
  have h1 : O.nn (sub K b (sub K x y)) := c.1
  have h2 : O.nn (sub K b (sub K y x)) := c.2
  refine ⟨K.mul (sub K b (sub K x y)) (sub K b (sub K y x)), O.nn_mul _ _ h1 h2, ?_⟩
  unfold sub; lib_ring

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include mul_inv in
theorem riemann_cauchy_sq (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (S : Nat → R) (n : Nat → Nat)
    (hp ε δ : Nat → R) (f : Nat → Nat → R) (D h : R) (hD : O.nn D) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one)
    (hpn : ∀ j, O.nn (hp j))
    (hS0 : ∀ j, S j = sumN K (fun k => K.mul (K.add (hp j) (hp j)) (f j k)) (n j))
    (hS1 : ∀ j, S (j + 1) = sumN K (fun i => K.mul (hp j) (f (j + 1) i)) (2 * n j))
    (h1 : ∀ j k, k < n j → Close K (posO K O) (ε j) (f (j + 1) (2 * k)) (f j k))
    (h2 : ∀ j k, k < n j → Close K (posO K O) (δ j) (f (j + 1) (2 * k + 1)) (f j k))
    (hb : ∀ j, Le K O.toCone (K.mul (sumN K (fun _ => K.mul (hp j) (K.add (ε j) (δ j))) (n j))
      (sumN K (fun _ => K.mul (hp j) (K.add (ε j) (δ j))) (n j))) (K.mul D (pwr K h j))) :
    Cauchy K (posO K O) S := by
  refine cauchy_sq K O inv mul_inv arch S D h hD hh hh2 (fun j => ?_)
  have c := riemann_step K (posO K O) (hp j) (ε j) (δ j) (hpn j) (f j) (f (j + 1)) (n j) (h1 j) (h2 j)
  rw [← hS0 j, ← hS1 j] at c
  exact le_trans' K O.toCone _ _ _ (sq_of_close K O _ _ _ c) (hb j)

end Gen
end RiemannCauchySq

#print axioms RiemannCauchySq.sq_of_close
#print axioms RiemannCauchySq.riemann_cauchy_sq
