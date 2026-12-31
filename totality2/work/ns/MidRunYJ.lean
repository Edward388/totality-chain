/-
  ns/MidRunYJ.lean — T37 goal G795cnR3-S3d-13 (one inner depth for the whole run of small data): under the two
  smallness conditions of ns/MidRunY.run_small_y (48 * 4 B <= nu/2 and 2 * 288 * 2 B <= nu/2 for B = Z_0 + T h^2)
  there is one inner depth J such that, for the midpoint run a_{t+1} = midIt a_t (J + 1) of ns/MidRun,
    - every step t < T is a Crank-Nicolson step with squared residual at most h^4 (ns/MidRunRes.run_res),
    - Z(a_t) <= Z_0 + t h^2 and ZY(a_t) <= ZY_0 + t h^2 for t <= T
  (run_all_y): J is picked with 2^J (nu/2) h^2 >= 2 (48 B^2 + 288 B BY + (nu/2) 6 B), which covers the depth
  conditions of run_mid, run_y and run_res at once (the last after cancelling nu/2, ns/PicardSize.nn_cancel).
  Lean 4 core plus ns/MidRunY, ns/MidRunRes, ns/PicardSize. Proofs by hand.
-/
import ns.MidRunY
import ns.MidRunRes
import ns.PicardSize

namespace MidRunYJ
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle MidRunY

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

set_option maxHeartbeats 0 in
/-- **Small data: one inner depth J makes every step t < T a Crank-Nicolson step with tolerance h^4 and bounds Z and ZY.** -/
theorem run_all_y (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : (M nu GalerkinCN.halfQ) ≠ zeroQ)
    (hhz : h ≠ zeroQ) (T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h))))
        (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))))))
    (hBW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))))
      (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))))) :
    ∃ J, (∀ t, t < T → Open.NS.CNStepE R nu h (Open.NS.pow4 h) (midRun R h nu J a0 t) (midRun R h nu J a0 (t + 1))) ∧ ∀ t, t ≤ T →
      ratPos.nn (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t)))) ∧
      ratPos.nn (A (A (MidOneY.ZY R h nu a0) (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (midRun R h nu J a0 t)))) := by
  have hq : ratPos.nn (M (M nu GalerkinCN.halfQ) (M h h)) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hnu hf_nn) (ratPos.nn_mul _ _ hh hh)
  have hqz : M (M nu GalerkinCN.halfQ) (M h h) ≠ zeroQ := MidGrow.mul_nz _ _ hz (MidGrow.mul_nz _ _ hhz hhz)
  have hBn : ratPos.nn (A (Zm R h nu a0) (M (castN ratR T) (M h h))) :=
    ratPos.nn_add _ _ (Zm_nn R h nu hh hnu a0) (ratPos.nn_mul _ _ (GridMap.castN_nn T) (ratPos.nn_mul _ _ hh hh))
  have hBWn : ratPos.nn (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) :=
    ratPos.nn_add _ _ (ZY_nn R h nu hh hnu a0) (ratPos.nn_mul _ _ (GridMap.castN_nn T) (ratPos.nn_mul _ _ hh hh))
  generalize eB : A (Zm R h nu a0) (M (castN ratR T) (M h h)) = B at hBnu hBW hBn
  generalize eBW : A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h)) = BW at hBWn
  obtain ⟨J, hJ0⟩ := PicardJ.j_pick (M (M nu GalerkinCN.halfQ) (M h h)) (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))) hq hqz
  have hc1 : ratPos.nn (M c48 (M B B)) := ratPos.nn_mul _ _ c48_nn' (ratPos.nn_mul _ _ hBn hBn)
  have hc2 : ratPos.nn (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)) := ratPos.nn_mul _ _ MidStepY.kc_nn (ratPos.nn_mul _ _ hBn hBWn)
  have hc3 : ratPos.nn (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B))) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hnu hf_nn)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hBn hBn) (ratPos.nn_add _ _ hBn hBn)) (ratPos.nn_add _ _ hBn hBn))
  have hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (A (M c48 (M B B)) (M c48 (M B B))))) :=
    ShiftSum.nn_eq _ (A (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (A (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))) (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))))))
        (A (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (A (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))))) (by
      generalize M c48 (M B B) = c1
      generalize M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW) = c2
      generalize M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)) = c3
      generalize M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)) = q
      lib_ring) (ratPos.nn_add _ _ hJ0 (ratPos.nn_add _ _ (ratPos.nn_add _ _ hc2 hc2) (ratPos.nn_add _ _ hc3 hc3)))
  have hJW : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)))) :=
    ShiftSum.nn_eq _ (A (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (A (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))) (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))))))
        (A (A (A (M c48 (M B B)) (M c48 (M B B))) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (A (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))))) (by
      generalize M c48 (M B B) = c1
      generalize M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW) = c2
      generalize M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)) = c3
      generalize M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)) = q
      lib_ring) (ratPos.nn_add _ _ hJ0 (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hc1 hc1) hc2) (ratPos.nn_add _ _ hc3 hc3)))
  have hJ6 : ratPos.nn (A (M (HalveSeq.tw J) (M h h)) (N (A (A (A B B) (A B B)) (A B B)))) :=
    PicardSize.nn_cancel (M nu GalerkinCN.halfQ) _ (ratPos.nn_mul _ _ hnu hf_nn) hz
      (ShiftSum.nn_eq _ (A (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h))) (N (A (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))) (A (A (M c48 (M B B)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B)))))))
          (A (A (A (M c48 (M B B)) (M c48 (M B B))) (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)) (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW)))) (M (M nu GalerkinCN.halfQ) (A (A (A B B) (A B B)) (A B B))))) (by
        generalize M c48 (M B B) = c1
        generalize M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M B BW) = c2
        generalize (A (A (A B B) (A B B)) (A B B)) = s6
        generalize HalveSeq.tw J = tw
        generalize M nu GalerkinCN.halfQ = n2
        generalize M h h = hh2
        lib_ring) (ratPos.nn_add _ _ hJ0 (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hc1 hc1) (ratPos.nn_add _ _ hc2 hc2)) hc3)))
  have hB : ratPos.nn (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h))))) := by
    rw [eB]
    exact ShiftSum.nn_eq _ ratR.zero (by generalize B = b; lib_ring) ratPos.nn_zero
  have hBWb : ratPos.nn (A BW (N (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))))) := by
    rw [eBW]
    exact ShiftSum.nn_eq _ ratR.zero (by generalize BW = b; lib_ring) ratPos.nn_zero
  exact ⟨J, MidRunRes.run_res R h nu B hh hnu hz J T a0 ha0 hB hBnu hJ hJ6, fun t ht => ⟨run_mid R h nu B hh hnu hz J T a0 ha0 hB hBnu hJ t ht,
    run_y R h nu B BW hh hnu hz J T a0 ha0 hB hBnu hJ hBW hBWb hJW t ht⟩⟩

end MidRunYJ

#print axioms MidRunYJ.run_all_y
