/-
  hodge/SegAngInv.lean — HODGE goal HC-T1d-2c-8a (the injective clause of the product triangulation, the Segre angle
  controls the factor angles): for Segre points p (x) q and r (x) s, the wedge sum is
  2 (|p|^2 |r|^2 |q|^2 |s|^2 - |<p, r>|^2 |<q, s>|^2) (hodge/SegAngle.lag4, dot4R, dot4I) and |<q, s>|^2 <= |q|^2 |s|^2,
  so an angle e between the Segre points gives the angle e between p and r, at one index when |q|^2 |s|^2 /= 0
  (seg_angN_inv, the exact identity
      |q|^2|s|^2 (e^2 |p|^2|r|^2 - 2 u) = (e^2 |P|^2|R|^2 - wedge4) + 2 (a^2 + b^2) v)
  and in the limit when |q|^2 |s|^2 /= 0 from some index on (seg_ang_inv). By symmetry the same holds for q and s.
    seg_angN_inv, seg_ang_inv
  Lean 4 core plus hodge/SegAngle, ns/PicardSize. Proofs by hand.
-/
import hodge.SegAngle
import ns.PicardSize

namespace SegAngInv
open Open.HodgeF LibRat Open.RQ LibRing SegAngle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The Segre angle controls the first factor angle, at one index.** -/
theorem seg_angN_inv (p0 p1 q0 q1 r0 r1 s0 s1 : GQ) (e : Q)
    (hQ : M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1)) ≠ zeroQ)
    (h : AngleLeN [gmul p0 q0, gmul p0 q1, gmul p1 q0, gmul p1 q1] [gmul r0 s0, gmul r0 s1, gmul r1 s0, gmul r1 s1] e) :
    AngleLeN [p0, p1] [r0, r1] e := by
  have k : ratPos.nn (A (M (M e e) (M (A (A (A (A ratR.zero (gnorm2 (gmul p0 q0))) (gnorm2 (gmul p0 q1))) (gnorm2 (gmul p1 q0))) (gnorm2 (gmul p1 q1))) (A (A (A (A ratR.zero (gnorm2 (gmul r0 s0))) (gnorm2 (gmul r0 s1))) (gnorm2 (gmul r1 s0))) (gnorm2 (gmul r1 s1))))) (N (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r1 s1))))))) := QLe.nn_sub_of_le h
  rw [lag4 (gmul p0 q0) (gmul p0 q1) (gmul p1 q0) (gmul p1 q1) (gmul r0 s0) (gmul r0 s1) (gmul r1 s0) (gmul r1 s1),
    dot4R p0 p1 q0 q1 r0 r1 s0 s1, dot4I p0 p1 q0 q1 r0 r1 s0 s1] at k
  have e5 : M (A (A (A (A ratR.zero (gnorm2 (gmul p0 q0))) (gnorm2 (gmul p0 q1))) (gnorm2 (gmul p1 q0))) (gnorm2 (gmul p1 q1))) (A (A (A (A ratR.zero (gnorm2 (gmul r0 s0))) (gnorm2 (gmul r0 s1))) (gnorm2 (gmul r1 s0))) (gnorm2 (gmul r1 s1))) = M (M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1))) (M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1))) := by
    rw [SegreP.gnorm2_mul p0 q0, SegreP.gnorm2_mul p0 q1, SegreP.gnorm2_mul p1 q0, SegreP.gnorm2_mul p1 q1,
      SegreP.gnorm2_mul r0 s0, SegreP.gnorm2_mul r0 s1, SegreP.gnorm2_mul r1 s0, SegreP.gnorm2_mul r1 s1]
    generalize gnorm2 p0 = a0
    generalize gnorm2 p1 = a1
    generalize gnorm2 q0 = b0
    generalize gnorm2 q1 = b1
    generalize gnorm2 r0 = c0
    generalize gnorm2 r1 = c1
    generalize gnorm2 s0 = d0
    generalize gnorm2 s1 = d1
    lib_ring
  rw [e5, lag2n p0 p1 r0 r1, lag2n q0 q1 s0 s1] at k
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1)))) (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul p0 r0) (gmul p0 r0)))) (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0)))) (gnorm2 (gsub (gmul p1 r0) (gmul p0 r1)))) (gnorm2 (gsub (gmul p1 r1) (gmul p1 r1))))))
  have gq : ratPos.nn (M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
        (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)))
  apply PicardSize.nn_cancel _ _ gq hQ
  rw [lag2 p0 p1 r0 r1, lag2n p0 p1 r0 r1, lag2n q0 q1 s0 s1]
  have hv : ratPos.nn (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0))) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  revert k hv
  generalize (A (dotR p0 r0) (dotR p1 r1)) = a
  generalize (A (dotI p0 r0) (dotI p1 r1)) = b
  generalize (A (dotR q0 s0) (dotR q1 s1)) = c
  generalize (A (dotI q0 s0) (dotI q1 s1)) = d
  generalize (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) = u
  generalize (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0))) = v
  intro k hv
  have t := ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_sq a) (ratPos.nn_sq b)) hv
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ k (ratPos.nn_add _ _ t t))

/-- **The Segre angle controls the first factor angle, in the limit.** -/
theorem seg_ang_inv (p0 p1 q0 q1 r0 r1 s0 s1 : CR) (e : Q)
    (hQ : ∃ N0, ∀ n, N0 ≤ n → M (A (A ratR.zero (gnorm2 (q0 n))) (gnorm2 (q1 n)))
      (A (A ratR.zero (gnorm2 (s0 n))) (gnorm2 (s1 n))) ≠ zeroQ)
    (h : AngleLe (SegreP.segre p0 p1 q0 q1) (SegreP.segre r0 r1 s0 s1) e) : AngleLe [p0, p1] [r0, r1] e := fun η hη => by
  obtain ⟨N0, hq⟩ := hQ
  obtain ⟨N1, k⟩ := h η hη
  refine ⟨N0 + N1, fun n hn => ?_⟩
  exact seg_angN_inv (p0 n) (p1 n) (q0 n) (q1 n) (r0 n) (r1 n) (s0 n) (s1 n) (addQ e η) (hq n (LibCauchy.le_l hn))
    (k n (LibCauchy.le_r hn))

end SegAngInv

#print axioms SegAngInv.seg_angN_inv
#print axioms SegAngInv.seg_ang_inv
