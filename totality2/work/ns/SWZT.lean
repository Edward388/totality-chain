/-
  ns/SWZT.lean — T37 goal G795cnR3-S3d-5 (the sizes of the Y chain): for the weight s(k) = |k1| + |k2| + |k3| of
  ns/SW1 and the Wiener sizes X = sum |u|, Y = sum s |u|, Z = sum s^2 |u|, T = sum s |k|^2 |u| over the box:
    sw_cast     s(k) is the image of the natural number |k1| + |k2| + |k3|
    k2_le       |k|^2 <= s(k) |k|^2 (s >= 1 off the origin, and |k|^2 <= s^2 = 0 at the origin)
    z_le_t      Z <= 3 T                (s^2 <= 3 |k|^2 <= 3 s |k|^2)
    yxz         Y^2 <= X Z              (Cauchy-Schwarz, ns/WCSK3.wcs with the weight s)
  With ns/NonlinY these give sum s |N(u)| <= 2C (Y^2 + X Z) <= 4C X Z <= 12 C X T: the nonlinear term of the Y chain
  is absorbed by the dissipation h (nu/2) T of ns/MidBallY once X is small.
  Lean 4 core plus ns/SW2, ns/GridMap, ns/MidKeepW. Proofs by hand.
-/
import ns.SW2
import ns.GridMap
import ns.MidKeepW

namespace SWZT
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **s(k) is the image of a natural number.** -/
theorem sw_cast (q : K3) : SW1.sw q = castN ratR (q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs) := by
  rw [SW2.sw_eq, GridMap.castN_add', GridMap.castN_add']
  have e1 : castN ratR q.1.natAbs = qAbs q.1 := RatArch.cast_q _
  have e2 : castN ratR q.2.1.natAbs = qAbs q.2.1 := RatArch.cast_q _
  have e3 : castN ratR q.2.2.natAbs = qAbs q.2.2 := RatArch.cast_q _
  rw [e1, e2, e3]

/-- **|k|^2 <= s(k) |k|^2.** -/
theorem k2_le (q : K3) : ratPos.nn (A (M (SW1.sw q) (k2 q)) (N (k2 q))) := by
  have h := SW1.sw_sq_ge q
  rw [sw_cast q] at h ⊢
  generalize q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs = n at h ⊢
  cases n with
  | zero =>
    have e : A (M (castN ratR 0) (k2 q)) (N (k2 q)) = A (M (castN ratR 0) (castN ratR 0)) (N (k2 q)) := by
      show A (M ratR.zero (k2 q)) (N (k2 q)) = A (M ratR.zero ratR.zero) (N (k2 q))
      generalize k2 q = w
      lib_ring
    rw [e]
    exact h
  | succ m =>
    have e : A (M (castN ratR (m + 1)) (k2 q)) (N (k2 q)) = M (castN ratR m) (k2 q) := by
      show A (M (A ratR.one (castN ratR m)) (k2 q)) (N (k2 q)) = M (castN ratR m) (k2 q)
      generalize castN ratR m = c
      generalize k2 q = w
      lib_ring
    rw [e]
    exact ratPos.nn_mul _ _ (GridMap.castN_nn m) (GridCoer.k2_nn q)

/-- **Z <= 3 T.** -/
theorem z_le_t (R : Nat) (u : K3 → V) :
    ratPos.nn (A (M (A (A ratR.one ratR.one) ratR.one) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (u q)))) (box R)))
      (N (lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R)))) := by
  have h3 : ratPos.nn (A (A ratR.one ratR.one) ratR.one) :=
    ShiftSum.nn_eq _ (castN ratR 3) (by
      show A (A ratR.one ratR.one) ratR.one = A ratR.one (A ratR.one (A ratR.one ratR.zero))
      lib_ring) (GridMap.castN_nn 3)
  have hq : ∀ q, q ∈ box R → ratPos.nn (A (M (A (A ratR.one ratR.one) ratR.one) (M (SW1.sw q) (M (k2 q) (vabs (u q)))))
      (N (M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))))) := fun q _ =>
    ShiftSum.nn_eq _ (A (M (A (A (A (k2 q) (k2 q)) (k2 q)) (N (M (SW1.sw q) (SW1.sw q)))) (vabs (u q)))
        (M (M (A (A ratR.one ratR.one) ratR.one) (A (M (SW1.sw q) (k2 q)) (N (k2 q)))) (vabs (u q))))
      (by
        generalize SW1.sw q = s
        generalize k2 q = w
        generalize vabs (u q) = x
        lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (SW1.sw_sq_le q) (vabs_nn _))
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ h3 (k2_le q)) (vabs_nn _)))
  have hs := lsum_le_mem _ _ (box R) hq
  rw [ShiftSum.lsum_mul (A (A ratR.one ratR.one) ratR.one) (fun q => M (SW1.sw q) (M (k2 q) (vabs (u q)))) (box R)] at hs
  exact hs

/-- **Y^2 <= X Z.** -/
theorem yxz (R : Nat) (u : K3 → V) :
    ratPos.nn (A (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R)))
      (N (M (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)) (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R))))) := by
  have e1 : lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R)
      = lsumK (fun q => M (vabs (u q)) (M (SW1.sw q) (SW1.sw q))) (box R) :=
    lsum_congr _ _ (fun q => by
      show M (SW1.sw q) (M (SW1.sw q) (vabs (u q))) = M (vabs (u q)) (M (SW1.sw q) (SW1.sw q))
      generalize SW1.sw q = a
      generalize vabs (u q) = b
      lib_ring) (box R)
  have e2 : lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R) = lsumK (fun q => M (vabs (u q)) (SW1.sw q)) (box R) :=
    lsum_congr _ _ (fun q => by
      show M (SW1.sw q) (vabs (u q)) = M (vabs (u q)) (SW1.sw q)
      generalize SW1.sw q = a
      generalize vabs (u q) = b
      lib_ring) (box R)
  rw [e1, e2]
  exact WCSK3.wcs (fun q => vabs (u q)) SW1.sw (fun q => vabs_nn (u q)) (box R)

end SWZT

#print axioms SWZT.sw_cast
#print axioms SWZT.k2_le
#print axioms SWZT.z_le_t
#print axioms SWZT.yxz
