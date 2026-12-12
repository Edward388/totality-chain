/-
  ym/RPLimit — T45, cycle 99 (node L3', last step): reflection positivity survives uniform kernel approximation.

  If K∞ = K_N + D_N with |D_N(x, y)| ≤ e_N and |F(x)| ≤ B(x), then
    rp_approx      Σ_x Σ_y F(x) F(y) K∞(x, y) ≥ Σ_x Σ_y F(x) F(y) K_N(x, y) − e_N (Σ_x B(x))²
  so with the truncations K_N of WilsonGram (each giving a nonnegative form) and e_N → 0 (the exponential tail of a
  bounded kernel), the Wilson form is ≥ −ε for every ε > 0, i.e. ≥ 0. Only the convergence of the exponential series
  (e_N → 0) remains cited.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.QuatTrace

namespace RPLimit

open YMChain Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {X : Type}

/-- **Approximate reflection positivity.** -/
theorem rp_approx (h1 : O.le K.zero K.one) (F B : X → R) (xs : List X) (Kinf KN D : X → X → R) (e : R)
    (he : O.le K.zero e) (hB : ∀ x, O.le K.zero (B x)) (hF : ∀ x, O.le (K.neg (B x)) (F x) ∧ O.le (F x) (B x))
    (hK : ∀ x y, Kinf x y = K.add (KN x y) (D x y)) (hD : ∀ x y, O.le (K.neg e) (D x y) ∧ O.le (D x y) e)
    (hN : O.le K.zero (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (KN x y)) xs) xs)) :
    O.le (K.neg (sumK K (fun x => sumK K (fun y => K.mul (K.mul (B x) (B y)) e) xs) xs))
      (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (Kinf x y)) xs) xs) := by
  have split : sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (Kinf x y)) xs) xs
      = K.add (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (KN x y)) xs) xs)
          (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (D x y)) xs) xs) := by
    rw [← sumK_add]
    refine sumK_ext K _ _ (fun x => ?_) xs
    rw [← sumK_add]
    exact sumK_ext K _ _ (fun y => by rw [hK, K.distrib]) xs
  have bd := bnd_sum K O _ _ xs (fun x _ => bnd_sum K O _ _ xs (fun y _ =>
    bnd_mul K O _ _ _ _ (O.mul_nonneg _ _ (hB x) (hB y)) he (bnd_mul K O _ _ _ _ (hB x) (hB y) (hF x) (hF y)) (hD x y)))
  rw [split]
  have := O.add_le_add _ _ _ _ hN bd.1
  rw [K.zero_add] at this
  exact this

end RPLimit

#print axioms RPLimit.rp_approx
