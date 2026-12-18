/-
  lib/EsymGirardRel.lean — T46 shared library: Girard-type relations among power sums of few variables
  (p_i = p_(ij)(L)), from the vanishing and the top of the exterior powers.
    pj_altk_big   ln L < k  ⇒  p_j(Lambda^k L) = 0
    det2_rel      ln L = 2  ⇒  2 det(L)^j = p^2 − p2
    cube2_rel     ln L = 2  ⇒  p^3 − 3 p p2 + 2 p3 = 0
    det3_rel      ln L = 3  ⇒  6 det(L)^j = p^3 − 3 p p2 + 2 p3
    quart3_rel    ln L = 3  ⇒  p^4 − 6 p^2 p2 + 3 p2^2 + 8 p p3 − 6 p4 = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymQuartChar

namespace LibEsymGirardRel
open DetChain LibRing LibNewton LibEsymSymPow LibEsymAltK LibEsymAltKChar LibEsymCubeChar LibEsymQuartChar LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem pj_altk_big (L : List V) (j r : Nat) : pj K (altk K L (ln L + r + 1)) j = K.zero := by
  rw [altk_big]; rfl

theorem det2_rel (L : List V) (hL : ln L = 2) (j : Nat) :
    K.add (LibTlatUpPow.pw K (prd K L) j) (LibTlatUpPow.pw K (prd K L) j)
      = K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j))) := by
  rw [← LibEsymAdamsSU2.pj_top, hL, LibEsymPleth22.tw]

theorem cube2_rel (L : List V) (hL : ln L = 2) (j : Nat) : K.add (K.add (K.mul (pj K L j) (K.mul (pj K L j) (pj K L j))) (K.neg (K.mul (castN K 3) (K.mul (pj K L j) (pj K L (j + j)))))) (K.add (pj K L (j + j + j)) (pj K L (j + j + j))) = K.zero := by
  have h0 := pj_altk_big K L j 0
  rw [hL] at h0
  rw [← alt3_char, show pj K (altk K L 3) j = K.zero from h0]
  lib_ring

theorem det3_rel (L : List V) (hL : ln L = 3) (j : Nat) :
    K.mul (castN K 6) (LibTlatUpPow.pw K (prd K L) j) = K.add (K.add (K.mul (pj K L j) (K.mul (pj K L j) (pj K L j))) (K.neg (K.mul (castN K 3) (K.mul (pj K L j) (pj K L (j + j)))))) (K.add (pj K L (j + j + j)) (pj K L (j + j + j))) := by
  rw [← LibEsymAdamsSU2.pj_top, hL]; exact alt3_char K L j

theorem quart3_rel (L : List V) (hL : ln L = 3) (j : Nat) :
    K.add (K.add (K.add (K.add (K.mul (K.mul (pj K L j) (pj K L j)) (K.mul (pj K L j) (pj K L j)))
          (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (K.mul (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (pj K L (j + j)) (pj K L (j + j)))))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))) (K.mul (pj K L j) (pj K L (j + j + j)))))
          (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) (pj K L (j + j + j + j)))) = K.zero := by
  have h0 := pj_altk_big K L j 0
  rw [hL] at h0
  rw [← alt4_char, show pj K (altk K L 4) j = K.zero from h0]
  lib_ring
end

end LibEsymGirardRel

#print axioms LibEsymGirardRel.pj_altk_big
#print axioms LibEsymGirardRel.det2_rel
#print axioms LibEsymGirardRel.cube2_rel
#print axioms LibEsymGirardRel.det3_rel
#print axioms LibEsymGirardRel.quart3_rel
