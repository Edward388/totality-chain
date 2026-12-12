/-
  lang/ValGeo — T43, cycle 481: the r-part of a geometric sum (step V4 of the general-modulus Dirichlet plan).

    gN_ndv     y ≡ 1 (mod r), r ∤ m ⇒ r ∤ gN(y, m)                  (in ℤ/r: geo(1, m) = m)
    gN_rpart   y^e ≡ 1 (mod r), r prime, r ∤ m ⇒
               r^k | gN(y, e·m)·X ⇔ r^k | gN(y, e)·X                (gN(y, e·m) = gN(y, e)·gN(y^e, m))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PhiS
import lang.Val

namespace ValGeo

open FTAChain ZMod Cheb TwoPrime

theorem gN_ndv (l y m : Nat) (hy : emb (ring (l + 1)) y = (ring (l + 1)).one) (hm : Dv (l + 1 + 1) m → False) :
    Dv (l + 1 + 1) (gN y m) → False := fun h => by
  have g := emb_dv (l + 1) _ h
  rw [emb_gN, hy, PhiS.geo_one] at g
  exact hm (dv_of_emb (l + 1) _ g)

theorem pw_emb (l y : Nat) : ∀ e, Frobenius.pw (ring (l + 1)) (emb (ring (l + 1)) y) e = emb (ring (l + 1)) (y ^ e)
  | 0 => rfl
  | e + 1 => by
    show (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (emb (ring (l + 1)) y) e) (emb (ring (l + 1)) y) = emb (ring (l + 1)) (y ^ e * y)
    rw [pw_emb l y e, emb_mul]

theorem gN_rpart (l y e m k X : Nat) (hpr : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hy : Frobenius.pw (ring (l + 1)) (emb (ring (l + 1)) y) e = (ring (l + 1)).one) (hm : Dv (l + 1 + 1) m → False) :
    (Dv ((l + 1 + 1) ^ k) (gN y (e * m) * X) → Dv ((l + 1 + 1) ^ k) (gN y e * X)) ∧
    (Dv ((l + 1 + 1) ^ k) (gN y e * X) → Dv ((l + 1 + 1) ^ k) (gN y (e * m) * X)) := by
  rw [gN_split]
  have hc := gN_ndv l (y ^ e) m (by rw [← pw_emb]; exact hy) hm
  refine ⟨fun h => Val.ppow_cancel l _ hpr hc k _ ?_, fun h => ?_⟩
  · rw [show gN (y ^ e) m * (gN y e * X) = gN y e * gN (y ^ e) m * X by
      generalize gN (y ^ e) m = U; generalize gN y e = V; lib_nat]; exact h
  · obtain ⟨c, hc⟩ := h
    exact ⟨c * gN (y ^ e) m, by
      rw [show gN y e * gN (y ^ e) m * X = gN (y ^ e) m * (gN y e * X) by
        generalize gN (y ^ e) m = U; generalize gN y e = V; lib_nat, hc]
      generalize gN (y ^ e) m = U; generalize (l + 1 + 1) ^ k = P; lib_nat⟩

end ValGeo

#print axioms ValGeo.gN_ndv
#print axioms ValGeo.pw_emb
#print axioms ValGeo.gN_rpart
