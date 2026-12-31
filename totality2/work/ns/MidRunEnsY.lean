/-
  ns/MidRunEnsY.lean — T37 goal G795cnR3-S3d-16 (small enstrophy of every state of the Y-bounded run): under the
  smallness conditions of ns/MidRunYJ.run_all_y there is one inner depth J such that the midpoint run
  a_{t+1} = midIt a_t (J + 1) has a Crank-Nicolson step with tolerance h^4 at every t < T, and every state a_t with
  t <= T has enstrophy at most BW^2, BW = ZY(a_0) + T h^2 (run_ens_y). Y(a_t) <= BW is ns/MidRunMidY.y_bound and
  E(u) <= Y(u)^2 is ns/EnsY.ens_y; Y^2 <= BW^2 from 0 <= Y <= BW (sq_le).
    sq_le      0 <= y <= b gives y^2 <= b^2
    run_ens_y  the run with CN steps and E(a_t) <= BW^2
  Lean 4 core plus ns/MidRunMidY, ns/EnsY. Proofs by hand.
-/
import ns.MidRunMidY
import ns.EnsY

namespace MidRunEnsY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle MidRunY

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **0 <= y <= b gives y^2 <= b^2.** -/
theorem sq_le (y b : Q) (hy : ratPos.nn y) (hb : ratPos.nn (A b (N y))) : ratPos.nn (A (M b b) (N (M y y))) :=
  ShiftSum.nn_eq _ (M (A b (N y)) (A (A b (N y)) (A y y))) (by
      generalize b = bb
      generalize y = yy
      lib_ring)
    (ratPos.nn_mul _ _ hb (ratPos.nn_add _ _ hb (ratPos.nn_add _ _ hy hy)))

set_option maxHeartbeats 0 in
/-- **Small data: one inner depth J gives CN steps with tolerance h^4 for t < T and E(a_t) <= BW^2 for t <= T.** -/
theorem run_ens_y (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : (M nu GalerkinCN.halfQ) ≠ zeroQ)
    (hhz : h ≠ zeroQ) (T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h))))
        (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))))))
    (hBW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))))
      (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))))) :
    ∃ J, (∀ t, t < T → Open.NS.CNStepE R nu h (Open.NS.pow4 h) (midRun R h nu J a0 t) (midRun R h nu J a0 (t + 1))) ∧
      ∀ t, t ≤ T → ratPos.nn (A (M (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))))
        (N (enstrophy R (midRun R h nu J a0 t)))) := by
  obtain ⟨J, hS, hZ⟩ := MidRunYJ.run_all_y R h nu hh hnu hz hhz T a0 ha0 hBnu hBW
  refine ⟨J, hS, fun t ht => ?_⟩
  have hB : ratPos.nn (A (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) (N (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))))) :=
    ShiftSum.nn_eq _ ratR.zero (by generalize A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h)) = b; lib_ring) ratPos.nn_zero
  have y := MidRunMidY.y_bound R h nu (MidOneY.ZY R h nu a0) (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) hh hnu T (midRun R h nu J a0)
    (fun s hs => (hZ s hs).2) hB t ht
  have s := sq_le (MidY.Yv R (midRun R h nu J a0 t)) (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) (MidY.yv_nn R _) y
  have e := EnsY.ens_y R (midRun R h nu J a0 t)
  exact ShiftSum.nn_eq _ (A (A (M (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h))) (A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h)))) (N (M (MidY.Yv R (midRun R h nu J a0 t)) (MidY.Yv R (midRun R h nu J a0 t)))))
      (A (M (MidY.Yv R (midRun R h nu J a0 t)) (MidY.Yv R (midRun R h nu J a0 t))) (N (enstrophy R (midRun R h nu J a0 t))))) (by
      generalize enstrophy R (midRun R h nu J a0 t) = ee
      generalize MidY.Yv R (midRun R h nu J a0 t) = yy
      generalize A (MidOneY.ZY R h nu a0) (M (castN ratR T) (M h h)) = b
      lib_ring)
    (ratPos.nn_add _ _ s e)

end MidRunEnsY

#print axioms MidRunEnsY.sq_le
#print axioms MidRunEnsY.run_ens_y
