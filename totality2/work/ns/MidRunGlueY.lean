/-
  ns/MidRunGlueY.lean — T37 goal G795cnR3-S3d-17 (the small-data run for one truncation R and one step count N): under
  the smallness conditions of ns/MidRunYJ.run_all_y for the truncated datum a_0 = trunc_R(fieldOf L) and the step
  h = 1/N, there is a good approximate Crank-Nicolson run (stmt/NSCNR2.CNRunG, all times) whose states t <= T have
  enstrophy at most B_W^2, B_W = Z_Y(a_0) + T h^2 (run_y_glue): the midpoint run of ns/MidRunEnsY.run_ens_y up to T
  (good states by ns/MidRunGood.run_good_s from ns/CNRunE.trunc_good), continued after T by ns/RunGlue.run_glue.
  What is left for G795cnR3 on small data is the choice of N0 that makes the smallness conditions hold uniformly in
  R (ns/Z0Bound) with T replaced by T N.
  Lean 4 core plus ns/MidRunEnsY, ns/MidRunGood, ns/RunGlue, ns/CNRunE. Proofs by hand.
-/
import ns.MidRunEnsY
import ns.MidRunGood
import ns.RunGlue
import ns.CNRunE

namespace MidRunGlueY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle MidRunY Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

set_option maxHeartbeats 0 in
/-- **Small data, one R and one N: a good approximate CN run with E(b_t) <= B_W^2 for t <= T.** -/
theorem run_y_glue (L : List (K3 × V)) (hRL : RealField L) (hDL : DivFree L) (R Nn : Nat) (hN : 0 < Nn)
    (h nu : Q) (eh : h = invQ (GalerkinQ.qI (Int.ofNat Nn))) (hh : ratPos.nn h) (hnu : ratPos.nn nu)
    (hz : (M nu GalerkinCN.halfQ) ≠ zeroQ) (hhz : h ≠ zeroQ) (T : Nat)
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (A (Zm R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h))) (A (Zm R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h))))
        (A (A (Zm R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h))) (A (Zm R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h)))))))))
    (hBW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))))
      (A (A (Zm R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h))) (A (Zm R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h))))))))  :
    ∃ b : Nat → K3 → V, CNRunG R Nn nu L b ∧
      ∀ t, t ≤ T → ratPos.nn (A (M (A (MidOneY.ZY R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h))) (A (MidOneY.ZY R h nu (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (M h h)))) (N (enstrophy R (b t)))) := by
  have g0 := CNRunE.trunc_good R L hRL hDL
  obtain ⟨J, hS, hE⟩ := MidRunEnsY.run_ens_y R h nu hh hnu hz hhz T (GalerkinCN.trunc R (fieldOf L)) g0.1 hBnu hBW
  subst eh
  obtain ⟨b, hb, heq⟩ := RunGlue.run_glue L nu hnu R Nn hN T (midRun R (invQ (GalerkinQ.qI (Int.ofNat Nn))) nu J (GalerkinCN.trunc R (fieldOf L)))
    rfl hS (fun t _ => MidRunGood.run_good_s R (invQ (GalerkinQ.qI (Int.ofNat Nn))) nu J (GalerkinCN.trunc R (fieldOf L)) g0 t)
  refine ⟨b, hb, fun t ht => ?_⟩
  rw [heq t ht]
  exact hE t ht

end MidRunGlueY

#print axioms MidRunGlueY.run_y_glue
