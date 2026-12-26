/-
  ns/ModeTwo.lean — T37 goal G795cnB2-c5 (iii) (Bessel for the two planar fields of one mode): for a planar mode h
  of the box (h_3 = 0, h /= 0) and a horizontal vector u (u_z = 0) with h . u = 0, the two dual coordinates
  F = u . (k-perp, 1) and G = u . (k-perp, i) satisfy
      (2F)^2 + (2G)^2 >= 2 |u|^2,
  since F^2 = |Re u|^2 |h|^2 - (h . Re u)^2 = |Re u|^2 |h|^2 (Lagrange in the plane) and |h|^2 >= 1
  (ns/Half2Norm.sp_ge1). The two-dimensional form of ns/ModeFour.mode_four.
    sq_h        |k-perp|^2 = h_1^2 + h_2^2 in Q
    mode_two    the statement
  Lean 4 core plus ns/ModeFour, ns/Half2Norm. Proofs by hand.
-/
import ns.ModeFour
import ns.Half2Norm

namespace ModeTwo
open LibRat LibRing GalerkinQ FlatV CrossBasis ModeFour Basis2D Half2Norm HalfE

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sq_h (h : K3) (hp : h.2.2 = 0) :
    qI (dot3 (spK h) (spK h)) = A (M (qI h.1) (qI h.1)) (M (qI h.2.1) (qI h.2.1)) := by
  rw [sp_dot h hp]
  show qI (h.1 * h.1 + h.2.1 * h.2.1 + h.2.2 * h.2.2) = _
  rw [hp, ← qI_add, ← qI_add, ← qI_mul, ← qI_mul, ← qI_mul]
  show A (A (M (qI h.1) (qI h.1)) (M (qI h.2.1) (qI h.2.1))) (M (qI 0) (qI 0)) = _
  have z : qI 0 = ratR.zero := rfl
  rw [z]
  lib_ring

/-- **Bessel for the two planar fields of one mode.** -/
theorem mode_two (R : Nat) (h : K3) (hb : inBox R h = true) (hp : h.2.2 = 0) (u : V) (hdiv : kdot h u = cz)
    (hz : u.z = cz) :
    ratPos.nn (A (A (M (A (vdot u (kvec (spK h) c1)) (vdot u (kvec (spK h) c1)))
                       (A (vdot u (kvec (spK h) c1)) (vdot u (kvec (spK h) c1))))
                    (M (A (vdot u (kvec (spK h) ci)) (vdot u (kvec (spK h) ci)))
                       (A (vdot u (kvec (spK h) ci)) (vdot u (kvec (spK h) ci)))))
      (N (A (vnorm2 u) (vnorm2 u)))) := by
  have hzr : u.z.re = ratR.zero := congrArg Cx.re hz
  have hzi : u.z.im = ratR.zero := congrArg Cx.im hz
  have hre : A (A (M (qI h.1) u.x.re) (M (qI h.2.1) u.y.re)) (M (qI h.2.2) u.z.re) = ratR.zero :=
    congrArg Cx.re hdiv
  have him : A (A (M (qI h.1) u.x.im) (M (qI h.2.1) u.y.im)) (M (qI h.2.2) u.z.im) = ratR.zero :=
    congrArg Cx.im hdiv
  have hS : ratPos.nn (A (A (M (qI h.1) (qI h.1)) (M (qI h.2.1) (qI h.2.1))) (N ratR.one)) := by
    have s := sp_ge1 R h hb hp
    rw [sq_h h hp] at s
    exact s
  have eF : vdot u (kvec (spK h) c1)
      = A (A (M u.x.re (N (qI h.2.1))) (M u.y.re (qI h.1))) (M u.z.re (qI 0)) := by
    refine (ModeFour.re_dot u (spK h)).trans ?_
    show A (A (M u.x.re (qI (-h.2.1))) (M u.y.re (qI h.1))) (M u.z.re (qI 0)) = _
    rw [← qI_neg]
    rfl
  have eG : vdot u (kvec (spK h) ci)
      = A (A (M u.x.im (N (qI h.2.1))) (M u.y.im (qI h.1))) (M u.z.im (qI 0)) := by
    refine (ModeFour.im_dot u (spK h)).trans ?_
    show A (A (M u.x.im (qI (-h.2.1))) (M u.y.im (qI h.1))) (M u.z.im (qI 0)) = _
    rw [← qI_neg]
    rfl
  rw [eF, eG, vn_split, hzr, hzi]
  rw [hzr] at hre
  rw [hzi] at him
  generalize u.x.re = a at hre ⊢
  generalize u.y.re = b at hre ⊢
  generalize u.x.im = c at him ⊢
  generalize u.y.im = d at him ⊢
  generalize qI h.1 = p at hre him hS ⊢
  generalize qI h.2.1 = q at hre him hS ⊢
  generalize qI h.2.2 = r at hre him
  generalize qI 0 = z0
  have f4 := four_nn
  exact ModeBessel.nn_eq _
    (A (A (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) (M (A (M a a) (M b b)) (A (A (M p p) (M q q)) (N ratR.one))))
          (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) (M (A (M c c) (M d d)) (A (A (M p p) (M q q)) (N ratR.one)))))
       (M (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (A (M a a) (M b b)) (A (M c c) (M d d)))))
    (by
      calc _ = A (A (A (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) (M (A (M a a) (M b b)) (A (A (M p p) (M q q)) (N ratR.one))))
                (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) (M (A (M c c) (M d d)) (A (A (M p p) (M q q)) (N ratR.one)))))
              (M (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (A (M a a) (M b b)) (A (M c c) (M d d)))))
            (N (A (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) (M (A (A (M p a) (M q b)) (M r ratR.zero)) (A (A (M p a) (M q b)) (M r ratR.zero))))
                  (M (A (A (M ratR.one ratR.one) (M ratR.one ratR.one)) (A (M ratR.one ratR.one) (M ratR.one ratR.one))) (M (A (A (M p c) (M q d)) (M r ratR.zero)) (A (A (M p c) (M q d)) (M r ratR.zero)))))) := by
              lib_ring
        _ = _ := by
              rw [hre, him]
              lib_ring)
    (ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ f4 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq a) (ratPos.nn_sq b)) hS))
        (ratPos.nn_mul _ _ f4 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq c) (ratPos.nn_sq d)) hS)))
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq a) (ratPos.nn_sq b))
          (ratPos.nn_add _ _ (ratPos.nn_sq c) (ratPos.nn_sq d)))))

end ModeTwo

#print axioms ModeTwo.sq_h
#print axioms ModeTwo.mode_two
