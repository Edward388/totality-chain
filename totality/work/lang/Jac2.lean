/-
  lang/Jac2 — T48, cycle 727: **the weighted translation moment** (OPEN 256a-split, J2, first half):
    wmoment   Σ_l (Σ_x w(x)χ(l + h(x)))² = −(Σ_x w(x))² + p·Σ_x Σ_y w(x)w(y)[h(x) = h(y)]
  (every weight w : 𝔽_p → ℤ and every h; translation_moment is w = 1). With w = χ, h = x⁴ this is Σ_c T(c)² for T(c) = Σχ(x⁵ + cx).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.LegendreMoment
import lang.Jac1

namespace Jac2

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem wmoment (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (w : Zp (2 * m + 1 + 1) → Int) (h : Zp (2 * m + 1 + 1) → Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun l => sumK LibInt.intR (fun x => w x * chi m ((ring (2 * m + 1 + 1)).add l (h x))) (L m) * sumK LibInt.intR (fun x => w x * chi m ((ring (2 * m + 1 + 1)).add l (h x))) (L m)) (L m)
      = -(sumK LibInt.intR w (L m) * sumK LibInt.intR w (L m))
        + JacobMoment.P m * sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => w x * w y * delta LibInt.intR (h x) (h y)) (L m)) (L m) := by
  rw [sumK_ext LibInt.intR _ (fun l => sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => w x * w y * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add l (h x)) ((ring (2 * m + 1 + 1)).add l (h y)))) (L m)) (L m)) (fun l => by
    show LibInt.intR.mul _ _ = _
    rw [sumK_mul]
    exact sumK_ext LibInt.intR _ _ (fun x => by
      show LibInt.intR.mul _ _ = _
      rw [mul_sumK]
      exact sumK_ext LibInt.intR _ _ (fun y => by
        show (w x * chi m _) * (w y * chi m _) = _
        rw [chi_mul m hpr]; lib_int) _) _)]
  rw [← sumK_swap LibInt.intR (fun x l => sumK LibInt.intR (fun y => w x * w y * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add l (h x)) ((ring (2 * m + 1 + 1)).add l (h y)))) (L m))]
  rw [sumK_ext LibInt.intR _ (fun x => sumK LibInt.intR (fun y => LibInt.intR.add (LibInt.intR.mul (-(w x)) (w y)) (LibInt.intR.mul (JacobMoment.P m) (w x * w y * delta LibInt.intR (h x) (h y)))) (L m)) (fun x => by
    rw [← sumK_swap LibInt.intR (fun y l => w x * w y * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add l (h x)) ((ring (2 * m + 1 + 1)).add l (h y))))]
    exact sumK_ext LibInt.intR _ _ (fun y => by
      have e := JacobMoment.inner m hpr (h x) (h y)
      rw [show sumK LibInt.intR (fun l => w x * w y * chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add l (h x)) ((ring (2 * m + 1 + 1)).add l (h y)))) (L m)
          = LibInt.intR.mul (w x * w y) (sumK LibInt.intR (fun l => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add l (h x)) ((ring (2 * m + 1 + 1)).add l (h y)))) (L m)) by
            rw [mul_sumK]; rfl, e]
      show (w x * w y) * (-1 + JacobMoment.P m * _) = -(w x) * w y + JacobMoment.P m * (w x * w y * _)
      rw [show delta JacobMoment.Z (h x) (h y) = delta LibInt.intR (h x) (h y) from rfl]; lib_int) _)]
  rw [sumK_ext LibInt.intR _ _ (fun x => sumK_add LibInt.intR _ _ _), sumK_add]
  rw [sumK_ext LibInt.intR (fun x => sumK LibInt.intR (fun y => LibInt.intR.mul (-(w x)) (w y)) (L m)) _ (fun x => (mul_sumK LibInt.intR _ _ _).symm)]
  rw [sumK_ext LibInt.intR (fun x => sumK LibInt.intR (fun y => LibInt.intR.mul (JacobMoment.P m) (w x * w y * delta LibInt.intR (h x) (h y))) (L m)) _ (fun x => (mul_sumK LibInt.intR _ _ _).symm)]
  rw [← mul_sumK, ← sumK_mul]
  show LibInt.intR.mul (sumK LibInt.intR (fun x => -(w x)) (L m)) _ + _ = _
  rw [show sumK LibInt.intR (fun x => -(w x)) (L m) = LibInt.intR.mul (-1) (sumK LibInt.intR w (L m)) by
    rw [mul_sumK]; exact sumK_ext LibInt.intR _ _ (fun x => by show _ = -1 * w x; lib_int) _]
  show (-1 * _) * _ + _ * _ = _
  lib_int

end Jac2

#print axioms Jac2.wmoment
