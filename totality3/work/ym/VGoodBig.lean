/-
  ym/VGoodBig — T45, W-pos single-ball route (W5, large L): the three single-decrease facts VPairAny.Good hold for
  every L ≥ 50 on the range (L+1)²·x ≤ 3 near Z = 1 (Z = 1 − x):
      good_big   L ≥ 50, 0 ≤ x, (L+1)²x ≤ 3  ⇒  0 ≤ α_L, 0 ≤ X_L, 0 ≤ A_L(L+1)
  (VAlphaBig.alpha_big with D = L − 3, VXBig.x_big with D = L − 7, VABig.a_big with D = L − 5, and VXLc.AL_split
  for the A component).  Lean 4 core only, no axioms.
-/
import ym.VAlphaBig
import ym.VABig
import ym.VXBig
import ym.VPairAny
import ym.VXLc

namespace VGoodBig

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

/-- **α_L, X_L, A_L(L+1) ≥ 0 for L ≥ 50 and (L+1)²x ≤ 3** -/
theorem good_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L : Nat) (x : R) (hL : 50 ≤ L) (hx : O.le K.zero x)
    (hv : O.le (K.mul (cN K ((L + 1) * (L + 1))) x) (cN K 3)) :
    VPairAny.Good K O (K.add K.one (K.neg x)) L := by
  have ⟨e, he⟩ := VQChunk.le_ex hL
  subst he
  refine ⟨?_, ?_, ?_⟩
  · have h := VAlphaBig.alpha_big K O h1 h10 (47 + e) x (Nat.le_add_right 47 e) hx
      (by rw [show 47 + e + 4 = 50 + e + 1 by lib_nat]; exact hv)
    rw [show 3 + (47 + e) = 50 + e by lib_nat] at h
    exact h
  · have h := VXBig.x_big K O h1 h10 (43 + e) x (Nat.le_add_right 43 e) hx
      (by rw [show 7 + (43 + e) + 1 = 50 + e + 1 by lib_nat]; exact hv)
    rw [show 7 + (43 + e) = 50 + e by lib_nat] at h
    exact h
  · have h := VABig.a_big K O h1 h10 (45 + e) x (Nat.le_add_right 45 e) hx
      (by rw [show 5 + (45 + e) + 1 = 50 + e + 1 by lib_nat]; exact hv)
    rw [show 5 + (45 + e) + 1 = 50 + e + 1 by lib_nat, show 5 + (45 + e) = 50 + e by lib_nat,
      VXLc.AL_split K _ (50 + e) (50 + e + 1)] at h
    exact h

end VGoodBig

#print axioms VGoodBig.good_big
