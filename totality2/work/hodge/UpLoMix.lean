/-
  hodge/UpLoMix.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, assembly): if the upper chart line [1 : q]
  (q = (a, b), |a| + |b| <= 1) and the lower chart line loL q' m (q' = (c, d), m = |c| + |d| <= 1) are within angle
  f, then the points Fv(q) and Fv5(q') of |K| are within 1200 f in every coordinate:
  hodge/UpLoAng.ul_ang (the wedge is at most the angle), hodge/UpLoBnd and hodge/UpLoBnd2 (the four closeness
  quantities are at most 300 f) and hodge/UpLoClose (closeness, 4 D). The probe tools/updown_probe.py found the
  exponent 2 for this pair (d^2 <= 7 F numerically); here the bound is linear in the angle f.
    pp_abs       pp x + pp (-x) = |x|
    up_lo_mix    the statement
  Lean 4 core plus hodge/UpLoAng, hodge/UpLoL1, hodge/UpLoBnd2, hodge/UpLoClose, hodge/KPtNN. Proofs by hand.
-/
import hodge.UpLoAng
import hodge.UpLoL1
import hodge.UpLoBnd2
import hodge.UpLoClose
import hodge.KPtNN

namespace UpLoMix
open Open.HodgeF LibRat Open.RQ LibRing PpLip LoClamp UpLoAbs UpLoW QAbs UpLoBnd UpLoBnd2 P1OctMap KPtUp KPtLo

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "k2" => A ratR.one ratR.one
local notation "k3" => A (A ratR.one ratR.one) ratR.one
local notation "K100" => M (A (A k2 k3) (A k2 k3)) (A (A k2 k3) (A k2 k3))

theorem pp_abs (x : Q) : A (pp x) (pp (N x)) = absQ x :=
  LoPoint.sq_inj _ _ (KPtNN.pp_pair_nn x) (abs_nn x) ((KPtNN.pp_pair_sq x).trans (abs_sq x).symm)

/-- **An upper and a lower chart line within angle f give points within 1200 f.** -/
theorem up_lo_mix (a b c d f : Q) (hf : ratPos.nn f)
    (hq : ratPos.nn (A ratR.one (N (A (absQ a) (absQ b)))))
    (hq' : ratPos.nn (A ratR.one (N (A (absQ c) (absQ d)))))
    (h : AngleLeN (upL (a, b) (A (absQ c) (absQ d))) (loL (c, d) (A (absQ c) (absQ d))) f) :
    CloseL (Fv (a, b)) (Fv5 (c, d))
      (A (A (M (M k3 K100) f) (M (M k3 K100) f)) (A (M (M k3 K100) f) (M (M k3 K100) f))) := by
  have hm0 : ratPos.nn (A (absQ c) (absQ d)) := ratPos.nn_add _ _ (abs_nn c) (abs_nn d)
  have hs : ratPos.nn (A (M (A (absQ c) (absQ d)) (A (absQ c) (absQ d))) (N (A (M c c) (M d d)))) := by
    have ec : M c c = M (absQ c) (absQ c) := (abs_sq c).symm
    have ed : M d d = M (absQ d) (absQ d) := (abs_sq d).symm
    rw [ec, ed]
    exact nn_eq (by lib_ring : A (M (A (absQ c) (absQ d)) (A (absQ c) (absQ d)))
        (N (A (M (absQ c) (absQ c)) (M (absQ d) (absQ d)))) = M k2 (M (absQ c) (absQ d)))
      (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ (abs_nn c) (abs_nn d)))
  have H := UpLoAng.ul_ang a b c d (A (absQ c) (absQ d)) f hq hm0 hq' hs h
  generalize hm : A (absQ c) (absQ d) = m at H hm0 hq' hs
  have H' : ratPos.nn (A (M (A (A (A k2 k2) (A k2 k2)) (A (A k2 k2) (A k2 k2))) (M f f))
      (N (M k2 (A (M (A (dl c d m) (N (M (A m m) (dt a b c d)))) (A (dl c d m) (N (M (A m m) (dt a b c d)))))
        (M (M (A m m) (cr a b c d)) (M (A m m) (cr a b c d))))))) :=
    nn_eq (by unfold dt cr; lib_ring) H
  obtain ⟨hR, hI⟩ := rw_bnd _ _ f hf H'
  have l1 := UpLoL1.l1_dot a b c d hq
  rw [hm] at l1
  have hmu := mu_bnd a b c d m f hf hm0 hq' l1 hR hI
  obtain ⟨hu, hv⟩ := u_bnd a b c d m f hf hm.symm hq' hmu hR hI
  obtain ⟨h1, h2, h3, h4⟩ := bnd_all a b c d m f hf hq hm.symm hq' hmu hu hv
  have hD : ratPos.nn (M (M k3 K100) f) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ k3_nn k100_nn) hf
  refine UpLoClose.up_lo_close (a, b) (c, d) _ hD h1 h2 ?_ ?_
  · have e : A (A ratR.one (N (A (A (pp a) (pp (N a))) (A (pp b) (pp (N b)))))) (N ratR.zero)
        = A ratR.one (N (A (absQ a) (absQ b))) := by
      rw [pp_abs a, pp_abs b]
      lib_ring
    show Bnd _ (A (A ratR.one (N (A (A (pp a) (pp (N a))) (A (pp b) (pp (N b)))))) (N ratR.zero))
    rw [e]
    exact h3
  · have e : A (A ratR.one (N (A (A (pp c) (pp (N c))) (A (pp d) (pp (N d)))))) (N ratR.zero)
        = A ratR.one (N m) := by
      rw [pp_abs c, pp_abs d, ← hm]
      lib_ring
    show Bnd _ (A (A ratR.one (N (A (A (pp c) (pp (N c))) (A (pp d) (pp (N d)))))) (N ratR.zero))
    rw [e]
    exact h4

end UpLoMix

#print axioms UpLoMix.pp_abs
#print axioms UpLoMix.up_lo_mix
