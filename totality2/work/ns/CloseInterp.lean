/-
  ns/CloseInterp.lean — T37 cycle 1742 (goal G852c): two schemes a, b with the grid Hölder bound
  |x_{k+j} − x_k|² ≤ j·G that are close at a grid time, (a_k − b_k)² ≤ D, stay close inside the step:
      (u_a(k + θ) − u_b(k + θ))² ≤ 3(θG + D + θG)    (0 ≤ θ ≤ 1).
  With PigeonVec + BoxClose (D = δ² at the grid times) and InterpGrid this is the ε/3 step of the
  Arzelà–Ascoli substitute. Over any cone; Lean 4 core, hand proofs, no axioms.
-/
import ns.InterpGrid

namespace CloseInterp
open DetChain NSChain LibRing InterpStep InterpCross InterpGrid

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem close_interp (a b : Nat → R) (G D : R)
    (ha : ∀ k j, Le K P (K.mul (sub K (a (k + j)) (a k)) (sub K (a (k + j)) (a k))) (nm K j G))
    (hb : ∀ k j, Le K P (K.mul (sub K (b (k + j)) (b k)) (sub K (b (k + j)) (b k))) (nm K j G))
    (k : Nat) (hD : Le K P (K.mul (sub K (a k) (b k)) (sub K (a k) (b k))) D)
    (θ e : R) (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one) :
    Le K P (K.mul (sub K (interp K a k θ) (interp K b k θ)) (sub K (interp K a k θ) (interp K b k θ)))
      (K.mul (three K) (K.add (K.mul θ G) (K.add D (K.mul θ G)))) := by
  have h1 := step_interp K P a G ha k θ e hθ he hθe
  have h3 := step_interp K P b G hb k θ e hθ he hθe
  have e3 : K.mul (sub K (interp K b k θ) (b k)) (sub K (interp K b k θ) (b k))
      = K.mul (sub K (b k) (interp K b k θ)) (sub K (b k) (interp K b k θ)) := by lib_ring
  rw [e3] at h3
  have s := le_add2' K P h1 (le_add2' K P hD h3)
  have e1 : sub K (interp K a k θ) (interp K b k θ)
      = K.add (sub K (interp K a k θ) (a k)) (K.add (sub K (a k) (b k)) (sub K (b k) (interp K b k θ))) := by
    lib_ring
  rw [e1]
  exact le_trans' K P _ _ _ (three_sq K P _ _ _) (le_mul_l K P (three K) (nn_three K P) s)

end Gen
end CloseInterp

#print axioms CloseInterp.close_interp
