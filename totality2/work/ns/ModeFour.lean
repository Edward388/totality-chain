/-
  ns/ModeFour.lean — T37 goal NS-CN1c-9e4j (3i3) (Bessel for the four basis fields of one mode): for a box mode h
  and a complex 3-vector u with h . u = 0 (both the real part U and the imaginary part W are orthogonal to h), the
  four numbers F1 = u . e1, G1 = u . i e1, F2 = u . e2, G2 = u . i e2 (e1 = h x auxA h, e2 = h x e1; these are
  U . e1, W . e1, U . e2, W . e2) satisfy
      (2 F1)^2 + (2 G1)^2 + (2 F2)^2 + (2 G2)^2 >= 2 |u|^2,
  which is the per-mode inequality of the global Bessel bound (the dual coordinates are 2 F1, ..., ns/DualWv).
  From ns/ModeBesselZ.mode_bessel_z applied to U and to W.
    four_ineq            the inequality from the two Bessel inequalities (a ring identity)
    re_dot, im_dot       u . c1 e and u . ci e in coordinates
    cross_q1, _q2, _q3   qI of the coordinates of a cross product
    vn_split             |u|^2 = |U|^2 + |W|^2
    mode_four            the statement
  Lean 4 core plus ns/DualWv, ns/ModeBesselZ. Proofs by hand.
-/
import ns.DualWv
import ns.ModeBesselZ

namespace ModeFour
open LibRat LibRing GalerkinQ FlatV CrossBasis HalfE ModeBesselZ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem four_nn : ratPos.nn (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))

/-- **The per-mode inequality from the two Bessel inequalities.** -/
theorem four_ineq (F1 F2 G1 G2 S T : Q) (b1 : ratPos.nn (A (A (M F1 F1) (M F2 F2)) (N S)))
    (b2 : ratPos.nn (A (A (M G1 G1) (M G2 G2)) (N T))) (hS : ratPos.nn S) (hT : ratPos.nn T) :
    ratPos.nn (A (A (A (M (A F1 F1) (A F1 F1)) (M (A G1 G1) (A G1 G1))) (A (M (A F2 F2) (A F2 F2)) (M (A G2 G2) (A G2 G2))))
      (N (A (A S T) (A S T)))) := by
  have t := ratPos.nn_add _ _
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ four_nn b1) (ratPos.nn_mul _ _ four_nn b2))
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hS hT) (ratPos.nn_add _ _ hS hT))
  have e : A (A (A (M (A F1 F1) (A F1 F1)) (M (A G1 G1) (A G1 G1))) (A (M (A F2 F2) (A F2 F2)) (M (A G2 G2) (A G2 G2))))
      (N (A (A S T) (A S T)))
      = A (A (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one)))
          (A (A (M F1 F1) (M F2 F2)) (N S)))
        (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one)))
          (A (A (M G1 G1) (M G2 G2)) (N T)))) (A (A S T) (A S T)) := by lib_ring
  rw [e]
  exact t

theorem re_dot (u : V) (e : K3) :
    vdot u (kvec e c1) = A (A (M u.x.re (qI e.1)) (M u.y.re (qI e.2.1))) (M u.z.re (qI e.2.2)) := by
  show A (A (A (A (A (M u.x.re (M (qI e.1) ratR.one)) (M u.x.im (M (qI e.1) ratR.zero)))
      (M u.y.re (M (qI e.2.1) ratR.one))) (M u.y.im (M (qI e.2.1) ratR.zero)))
      (M u.z.re (M (qI e.2.2) ratR.one))) (M u.z.im (M (qI e.2.2) ratR.zero))
    = A (A (M u.x.re (qI e.1)) (M u.y.re (qI e.2.1))) (M u.z.re (qI e.2.2))
  lib_ring

theorem im_dot (u : V) (e : K3) :
    vdot u (kvec e ci) = A (A (M u.x.im (qI e.1)) (M u.y.im (qI e.2.1))) (M u.z.im (qI e.2.2)) := by
  show A (A (A (A (A (M u.x.re (M (qI e.1) ratR.zero)) (M u.x.im (M (qI e.1) ratR.one)))
      (M u.y.re (M (qI e.2.1) ratR.zero))) (M u.y.im (M (qI e.2.1) ratR.one)))
      (M u.z.re (M (qI e.2.2) ratR.zero))) (M u.z.im (M (qI e.2.2) ratR.one))
    = A (A (M u.x.im (qI e.1)) (M u.y.im (qI e.2.1))) (M u.z.im (qI e.2.2))
  lib_ring

theorem cross_q1 (k e : K3) : qI (crossI k e).1 = A (M (qI k.2.1) (qI e.2.2)) (N (M (qI k.2.2) (qI e.2.1))) := by
  show qI (k.2.1 * e.2.2 + -(k.2.2 * e.2.1)) = _
  rw [Triad.qI_add, Triad.qI_neg, ← qI_mul, ← qI_mul]
  all_goals rfl

theorem cross_q2 (k e : K3) : qI (crossI k e).2.1 = A (M (qI k.2.2) (qI e.1)) (N (M (qI k.1) (qI e.2.2))) := by
  show qI (k.2.2 * e.1 + -(k.1 * e.2.2)) = _
  rw [Triad.qI_add, Triad.qI_neg, ← qI_mul, ← qI_mul]
  all_goals rfl

theorem cross_q3 (k e : K3) : qI (crossI k e).2.2 = A (M (qI k.1) (qI e.2.1)) (N (M (qI k.2.1) (qI e.1))) := by
  show qI (k.1 * e.2.1 + -(k.2.1 * e.1)) = _
  rw [Triad.qI_add, Triad.qI_neg, ← qI_mul, ← qI_mul]
  all_goals rfl

theorem vn_split (u : V) : vnorm2 u =
    A (A (A (M u.x.re u.x.re) (M u.y.re u.y.re)) (M u.z.re u.z.re))
      (A (A (M u.x.im u.x.im) (M u.y.im u.y.im)) (M u.z.im u.z.im)) := by
  show A (A (A (M u.x.re u.x.re) (M u.x.im u.x.im)) (A (M u.y.re u.y.re) (M u.y.im u.y.im)))
      (A (M u.z.re u.z.re) (M u.z.im u.z.im)) = _
  lib_ring

theorem sq3_nn (a b c : Q) : ratPos.nn (A (A (M a a) (M b b)) (M c c)) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq a) (ratPos.nn_sq b)) (ratPos.nn_sq c)

/-- **Bessel for the four basis fields of one mode.** -/
theorem mode_four (R : Nat) (h : K3) (hb : inBox R h = true) (u : V) (hdiv : kdot h u = cz) :
    ratPos.nn (A (A (A (M (A (vdot u (kvec (HalfBasis.e1 h) c1)) (vdot u (kvec (HalfBasis.e1 h) c1)))
                           (A (vdot u (kvec (HalfBasis.e1 h) c1)) (vdot u (kvec (HalfBasis.e1 h) c1))))
                        (M (A (vdot u (kvec (HalfBasis.e1 h) ci)) (vdot u (kvec (HalfBasis.e1 h) ci)))
                           (A (vdot u (kvec (HalfBasis.e1 h) ci)) (vdot u (kvec (HalfBasis.e1 h) ci)))))
                     (A (M (A (vdot u (kvec (crossI h (HalfBasis.e1 h)) c1)) (vdot u (kvec (crossI h (HalfBasis.e1 h)) c1)))
                           (A (vdot u (kvec (crossI h (HalfBasis.e1 h)) c1)) (vdot u (kvec (crossI h (HalfBasis.e1 h)) c1))))
                        (M (A (vdot u (kvec (crossI h (HalfBasis.e1 h)) ci)) (vdot u (kvec (crossI h (HalfBasis.e1 h)) ci)))
                           (A (vdot u (kvec (crossI h (HalfBasis.e1 h)) ci)) (vdot u (kvec (crossI h (HalfBasis.e1 h)) ci))))))
      (N (A (vnorm2 u) (vnorm2 u)))) := by
  have hk := HalfBasis.k_nz R h hb
  have he : dot3 (crossI h (HalfBasis.auxA h)) (crossI h (HalfBasis.auxA h)) ≠ 0 := HalfBasis.e1_nz R h hb
  have hre : A (A (M (qI h.1) u.x.re) (M (qI h.2.1) u.y.re)) (M (qI h.2.2) u.z.re) = ratR.zero :=
    congrArg Cx.re hdiv
  have him : A (A (M (qI h.1) u.x.im) (M (qI h.2.1) u.y.im)) (M (qI h.2.2) u.z.im) = ratR.zero :=
    congrArg Cx.im hdiv
  have hu : A (A (M u.x.re (qI h.1)) (M u.y.re (qI h.2.1))) (M u.z.re (qI h.2.2)) = ratR.zero :=
    calc A (A (M u.x.re (qI h.1)) (M u.y.re (qI h.2.1))) (M u.z.re (qI h.2.2))
        = A (A (M (qI h.1) u.x.re) (M (qI h.2.1) u.y.re)) (M (qI h.2.2) u.z.re) := by lib_ring
      _ = ratR.zero := hre
  have hw : A (A (M u.x.im (qI h.1)) (M u.y.im (qI h.2.1))) (M u.z.im (qI h.2.2)) = ratR.zero :=
    calc A (A (M u.x.im (qI h.1)) (M u.y.im (qI h.2.1))) (M u.z.im (qI h.2.2))
        = A (A (M (qI h.1) u.x.im) (M (qI h.2.1) u.y.im)) (M (qI h.2.2) u.z.im) := by lib_ring
      _ = ratR.zero := him
  have b1 := mode_bessel_z h (HalfBasis.auxA h) u.x.re u.y.re u.z.re hk he hu
  have b2 := mode_bessel_z h (HalfBasis.auxA h) u.x.im u.y.im u.z.im hk he hw
  have eF2 : vdot u (kvec (crossI h (HalfBasis.e1 h)) c1)
      = A (A (M u.x.re (A (M (qI h.2.1) (qI (crossI h (HalfBasis.auxA h)).2.2)) (N (M (qI h.2.2) (qI (crossI h (HalfBasis.auxA h)).2.1)))))
          (M u.y.re (A (M (qI h.2.2) (qI (crossI h (HalfBasis.auxA h)).1)) (N (M (qI h.1) (qI (crossI h (HalfBasis.auxA h)).2.2))))))
          (M u.z.re (A (M (qI h.1) (qI (crossI h (HalfBasis.auxA h)).2.1)) (N (M (qI h.2.1) (qI (crossI h (HalfBasis.auxA h)).1))))) := by
    rw [re_dot, cross_q1 h (HalfBasis.e1 h), cross_q2 h (HalfBasis.e1 h), cross_q3 h (HalfBasis.e1 h)]
    all_goals rfl
  have eG2 : vdot u (kvec (crossI h (HalfBasis.e1 h)) ci)
      = A (A (M u.x.im (A (M (qI h.2.1) (qI (crossI h (HalfBasis.auxA h)).2.2)) (N (M (qI h.2.2) (qI (crossI h (HalfBasis.auxA h)).2.1)))))
          (M u.y.im (A (M (qI h.2.2) (qI (crossI h (HalfBasis.auxA h)).1)) (N (M (qI h.1) (qI (crossI h (HalfBasis.auxA h)).2.2))))))
          (M u.z.im (A (M (qI h.1) (qI (crossI h (HalfBasis.auxA h)).2.1)) (N (M (qI h.2.1) (qI (crossI h (HalfBasis.auxA h)).1))))) := by
    rw [im_dot, cross_q1 h (HalfBasis.e1 h), cross_q2 h (HalfBasis.e1 h), cross_q3 h (HalfBasis.e1 h)]
    all_goals rfl
  have eF1 : vdot u (kvec (HalfBasis.e1 h) c1)
      = A (A (M u.x.re (qI (crossI h (HalfBasis.auxA h)).1)) (M u.y.re (qI (crossI h (HalfBasis.auxA h)).2.1)))
          (M u.z.re (qI (crossI h (HalfBasis.auxA h)).2.2)) := re_dot u _
  have eG1 : vdot u (kvec (HalfBasis.e1 h) ci)
      = A (A (M u.x.im (qI (crossI h (HalfBasis.auxA h)).1)) (M u.y.im (qI (crossI h (HalfBasis.auxA h)).2.1)))
          (M u.z.im (qI (crossI h (HalfBasis.auxA h)).2.2)) := im_dot u _
  rw [eF1, eG1, eF2, eG2, vn_split]
  exact four_ineq _ _ _ _ _ _ b1 b2 (sq3_nn _ _ _) (sq3_nn _ _ _)

end ModeFour

#print axioms ModeFour.four_nn
#print axioms ModeFour.four_ineq
#print axioms ModeFour.re_dot
#print axioms ModeFour.im_dot
#print axioms ModeFour.cross_q1
#print axioms ModeFour.cross_q2
#print axioms ModeFour.cross_q3
#print axioms ModeFour.vn_split
#print axioms ModeFour.sq3_nn
#print axioms ModeFour.mode_four
