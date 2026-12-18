/-
  hodge/UpLoAng.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, the angle bounds the wedge): if the upper
  chart line [1 : q] (|q|_1 <= 1) and the lower chart line loL q' m (|q'|^2 <= m^2, 0 <= m <= 1) are within angle f
  (AngleLeN), then the wedge W of hodge/UpLoW satisfies 2 |W|^2 <= 16 f^2: from hodge/AngW2.ang_wedge
  (f^2 |z|^2 |w|^2 >= 2 |W|^2), |z|^2 <= 2 (hodge/InjUp2.sq_le_one) and |w|^2 <= 8 (hodge/UpLoNorm.w_le8).
    w_norm     |w|^2 written with D
    ul_ang     the statement, with W in the coordinates of hodge/UpLoW.wedge_ul
  Lean 4 core plus hodge/AngW2, hodge/InjUp2, hodge/UpLoNorm. Proofs by hand.
-/
import hodge.AngW2
import hodge.InjUp2
import hodge.UpLoNorm

namespace UpLoAng
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap LibRing AngleW UpLoW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **The squared length of the lower chart line.** -/
theorem w_norm (c d m : Q) :
    A (gnorm2 (gscale (addQ m m) (gconj (c, d))))
        (gnorm2 (subQ (addQ (addQ (gnorm2 (c, d)) (gnorm2 (c, d))) (addQ oneQ oneQ)) (addQ m m), zeroQ))
      = A (M (M (A m m) (A m m)) (A (M c c) (M d d))) (M (dl c d m) (dl c d m)) := by
  show A (A (M (M (A m m) c) (M (A m m) c)) (M (M (A m m) (N d)) (M (A m m) (N d))))
      (A (M (dl c d m) (dl c d m)) (M ratR.zero ratR.zero)) = _
  generalize dl c d m = D
  lib_ring

/-- **The wedge of an upper and a lower chart line is bounded by the angle.** -/
theorem ul_ang (a b c d m f : Q)
    (hq : ratPos.nn (A ratR.one (N (A (absQ a) (absQ b)))))
    (hm0 : ratPos.nn m) (hm1 : ratPos.nn (A ratR.one (N m)))
    (hs : ratPos.nn (A (M m m) (N (A (M c c) (M d d)))))
    (h : AngleLeN (upL (a, b) m) (loL (c, d) m) f) :
    ratPos.nn (A (M (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (M f f))
      (N (M T2 (A (M (A (dl c d m) (N (M (A m m) (A (M a c) (M b d)))))
          (A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))))
        (M (M (A m m) (A m m)) (M (A (M b c) (N (M a d))) (A (M b c) (N (M a d))))))))) := by
  have H := AngW2.ang_wedge (oneQ, zeroQ) (a, b) (gscale (addQ m m) (gconj (c, d)))
    (subQ (addQ (addQ (gnorm2 (c, d)) (gnorm2 (c, d))) (addQ oneQ oneQ)) (addQ m m), zeroQ) f h
  have ew : gsub (gmul (oneQ, zeroQ) (subQ (addQ (addQ (gnorm2 (c, d)) (gnorm2 (c, d))) (addQ oneQ oneQ)) (addQ m m),
        zeroQ)) (gmul (a, b) (gscale (addQ m m) (gconj (c, d))))
      = (A (dl c d m) (N (M (A m m) (A (M a c) (M b d)))), N (M (A m m) (A (M b c) (N (M a d))))) :=
    wedge_ul a b c d m
  rw [ew, wedge_sq, w_norm, InjUp1.g2_one] at H
  have hz : ratPos.nn (A ratR.one (N (gnorm2 (a, b)))) := InjUp2.sq_le_one (a, b) hq
  have hw := UpLoNorm.w_le8 c d m hm0 hm1 hs
  have hz0 : ratPos.nn (gnorm2 (a, b)) := ratPos.nn_add _ _ (ratPos.nn_sq a) (ratPos.nn_sq b)
  generalize gnorm2 (a, b) = Z at H hz hz0
  generalize A (M (M (A m m) (A m m)) (A (M c c) (M d d))) (M (dl c d m) (dl c d m)) = Wn at H hw
  generalize A (M (A (dl c d m) (N (M (A m m) (A (M a c) (M b d)))))
      (A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))))
    (M (M (A m m) (A m m)) (M (A (M b c) (N (M a d))) (A (M b c) (N (M a d))))) = X at H ⊢
  have e : A (M (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (M f f)) (N (M T2 X))
      = A (A (M (M f f) (M (A ratR.one Z) Wn)) (N (M T2 X)))
          (M (M f f) (A (M (A ratR.one (N Z)) (A (A T2 T2) (A T2 T2)))
            (M (A ratR.one Z) (A (A (A T2 T2) (A T2 T2)) (N Wn))))) := by lib_ring
  rw [e]
  have hW' : ratPos.nn (A (A (A T2 T2) (A T2 T2)) (N Wn)) := hw
  exact ratPos.nn_add _ _ H (ratPos.nn_mul _ _ (ratPos.nn_sq f)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hz (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
      (ratPos.nn_add _ _ ex_one_nn ex_one_nn)) (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
      (ratPos.nn_add _ _ ex_one_nn ex_one_nn))))
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ ex_one_nn hz0) hW')))

end UpLoAng

#print axioms UpLoAng.w_norm
#print axioms UpLoAng.ul_ang
