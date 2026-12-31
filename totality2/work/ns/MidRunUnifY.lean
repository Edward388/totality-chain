/-
  ns/MidRunUnifY.lean — T37 goal G795cnR3-L-2 (restart tool for the all-data cell): the small-data theorem of
  ns/MidRunExistsY with the bound B and the step threshold N0 depending only on upper bounds of the sizes of the datum.
  For nu > 0, T, and bounds Xb, Db, Yb, Tb with K1 Xb < nu/2 and K2 Xb < nu/2 (SmallB), there are B and N0 such that
  every real divergence-free datum L with X0 L <= Xb, D0 L <= Db, Y0 L <= Yb, T0 L <= Tb has, for every N >= N0 and
  every box size R, a good approximate Crank-Nicolson run with enstrophy <= B = (Yb + (nu/2) Tb + T)^2 up to step T N
  (small_r3U). This is what restarting the small-data chain from a later state needs: B and N0 do not see the state.
    zidB, zyB   the size conditions of ns/Z0Bound with the data sizes replaced by their bounds
    small_r3U   the uniform statement G795cnR3unif
  Lean 4 core plus ns/MidRunExistsY. Proofs by hand.
-/
import ns.MidRunExistsY

namespace MidRunUnifY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle MidRunY Open.NS MidRunExistsY

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Small bound: K1 Xb < nu/2 and K2 Xb < nu/2.** -/
def SmallB (Xb ν : Q) : Prop :=
  0 < (A (M ν GalerkinCN.halfQ) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) Xb))).num ∧ 0 < (A (M ν GalerkinCN.halfQ) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) Xb))).num

/-- **G795cnR3 for small data, uniform in the datum below given size bounds.** -/
def G795cnR3unif : Prop :=
  ∀ (ν : Q) (T : Nat) (Xb Db Yb Tb : Q), 0 < ν.num → SmallB Xb ν →
    ∃ B : Q, ∃ N0 : Nat, ∀ (L : List (K3 × V)), RealField L → DivFree L →
      ratPos.nn (A Xb (N (Z0Bound.X0 L))) → ratPos.nn (A Db (N (Z0Bound.D0 L))) →
      ratPos.nn (A Yb (N (Y0Bound.Y0 L))) → ratPos.nn (A Tb (N (Z0Bound.T0 L))) →
      ∀ (Nn R : Nat), N0 ≤ Nn → 0 < Nn →
        ∃ a : Nat → K3 → V, CNRunG R Nn ν L a ∧ ∀ t, t ≤ T * Nn → GalerkinQ.leQ (enstrophy R (a t)) B

/-- The X condition with bounds. -/
theorem zidB (X Xb h w D Db c Z : Q) :
    A (A Xb (M h (A (M w Db) c))) (N (A Z (M c h)))
      = A (A (A (A X (M (M h w) D)) (N Z)) (A Xb (N X))) (M (M h w) (A Db (N D))) := by
  lib_ring

/-- The Y condition with bounds. -/
theorem zyB (Y Yb h w T0 Tb Z : Q) :
    A (A Yb (M (M h w) Tb)) (N Z) = A (A (A (A Y (M (M h w) T0)) (N Z)) (A Yb (N Y))) (M (M h w) (A Tb (N T0))) := by
  lib_ring

set_option maxHeartbeats 0 in
/-- **G795cnR3 for small data, uniform in the datum.** -/
theorem small_r3U : G795cnR3unif := fun ν T Xb Db Yb Tb hν hs => by
  have hnu : ratPos.nn ν := CNRunE.nn_of_pos ν hν
  have hw : ratPos.nn (M ν GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu MidNext.hf_nn
  have m1n : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) Xb))) := CNRunE.nn_of_pos _ hs.1
  have m2n : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) Xb))) := CNRunE.nn_of_pos _ hs.2
  obtain ⟨n1, k1⟩ := pick (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (A (M (M ν GalerkinCN.halfQ) Db) (castN ratR T)) _ hs.1
  obtain ⟨n2, k2⟩ := pick (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (A (M (M ν GalerkinCN.halfQ) Db) (castN ratR T)) _ hs.2
  refine ⟨M (A (A Yb (M (M ν GalerkinCN.halfQ) Tb)) (castN ratR T)) (A (A Yb (M (M ν GalerkinCN.halfQ) Tb)) (castN ratR T)), n1 + n2, fun L hR hD bX bD bY bT Nn R hle hN => ?_⟩
  have hh : ratPos.nn (invQ (GalerkinQ.qI (Int.ofNat Nn))) := Enst2DUnif.nn_h Nn
  have hz : (M ν GalerkinCN.halfQ) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν)
    (Enst2DBound.h_ne 2 (Nat.succ_le_succ (Nat.zero_le 1)))
  have hhz : (invQ (GalerkinQ.qI (Int.ofNat Nn))) ≠ zeroQ := Enst2DBound.h_ne Nn hN
  have eT := steps_h T Nn hN
  have zm := Z0Bound.zm_bound R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν hh hnu L
  have zy := Z0Bound.zy_bound R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν hh hnu L
  have h1 := h_le (n1 + n2) Nn hle hN
  have h1' := h_le 1 Nn hN hN
  rw [cast_one] at h1'
  have cT := cast_nn T
  have hT0 : ratPos.nn (Z0Bound.T0 L) :=
    PpLip.nn_eq (show (Z0Bound.T0 L) = A (A (Z0Bound.T0 L) (N (MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L))))) (MidKeepY.wT R (GalerkinCN.trunc R (fieldOf L))) by lib_ring)
      (ratPos.nn_add _ _ (Z0Bound.t0_bound R L) (MidKeepY.wT_nn R _))
  have hTb : ratPos.nn Tb :=
    PpLip.nn_eq (show Tb = A (A Tb (N (Z0Bound.T0 L))) (Z0Bound.T0 L) by lib_ring) (ratPos.nn_add _ _ bT hT0)
  have hZY := MidRunY.ZY_nn R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν hh hnu (GalerkinCN.trunc R (fieldOf L))
  have hhw : ratPos.nn (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (M ν GalerkinCN.halfQ)) := ratPos.nn_mul _ _ hh hw
  have hZ : ratPos.nn (A (A Xb (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (A (M (M ν GalerkinCN.halfQ) Db) (castN ratR T)))) (N (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))) := by
    rw [zidB (Z0Bound.X0 L)]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ zm bX) (ratPos.nn_mul _ _ hhw bD)
  have hN1 : ratPos.nn (A (M (castN ratR (n1 + n2)) (A (M ν GalerkinCN.halfQ) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) Xb)))) (N (M (M c48 (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (A (M (M ν GalerkinCN.halfQ) Db) (castN ratR T))))) := by
    rw [GridMap.castN_add', nid1]
    exact ratPos.nn_add _ _ k1 (ratPos.nn_mul _ _ (cast_nn n2) m1n)
  have hN2 : ratPos.nn (A (M (castN ratR (n1 + n2)) (A (M ν GalerkinCN.halfQ) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) Xb)))) (N (M (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A ratR.one ratR.one)) (A (M (M ν GalerkinCN.halfQ) Db) (castN ratR T))))) := by
    rw [GridMap.castN_add', nid2]
    exact ratPos.nn_add _ _ k2 (ratPos.nn_mul _ _ (cast_nn n1) m2n)
  have hS1 := core _ _ _ _ _ _ _ k1_nn hh hZ m1n hN1 h1
  have hS2 := core _ _ _ _ _ _ _ k2_nn hh hZ m2n hN2 h1
  have hBnu : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M c48 (A (A (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))) (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))) (A (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))) (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))))))) := by
    rw [eT, lin1]
    exact hS1
  have hBW : ratPos.nn (A (M ν GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))) (A (Zm R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR (T * Nn)) (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (invQ (GalerkinQ.qI (Int.ofNat Nn)))))))))) := by
    rw [eT, lin2]
    exact hS2
  obtain ⟨b, hb, hE⟩ := MidRunGlueY.run_y_glue L hR hD R Nn hN (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν rfl hh hnu hz hhz (T * Nn) hBnu hBW
  refine ⟨b, hb, fun t ht => ?_⟩
  have e := hE t ht
  rw [eT] at e
  have hy : ratPos.nn (A (MidOneY.ZY R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))))) := ratPos.nn_add _ _ hZY (ratPos.nn_mul _ _ cT hh)
  have zyb : ratPos.nn (A (A Yb (M (M (invQ (GalerkinQ.qI (Int.ofNat Nn))) (M ν GalerkinCN.halfQ)) Tb)) (N (MidOneY.ZY R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))))) := by
    rw [zyB (Y0Bound.Y0 L) Yb (invQ (GalerkinQ.qI (Int.ofNat Nn))) (M ν GalerkinCN.halfQ) (Z0Bound.T0 L) Tb]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ zy bY) (ratPos.nn_mul _ _ hhw bT)
  have hby : ratPos.nn (A (A (A Yb (M (M ν GalerkinCN.halfQ) Tb)) (castN ratR T)) (N (A (MidOneY.ZY R (invQ (GalerkinQ.qI (Int.ofNat Nn))) ν (GalerkinCN.trunc R (fieldOf L))) (M (castN ratR T) (invQ (GalerkinQ.qI (Int.ofNat Nn))))))) := by
    rw [bid]
    exact ratPos.nn_add _ _ zyb (ratPos.nn_mul _ _ h1' (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hw hTb) cT))
  exact QLe.le_of_nn_sub (fin _ _ _ (MidRunEnsY.sq_le _ _ hy hby) e)

end MidRunUnifY

#print axioms MidRunUnifY.SmallB
#print axioms MidRunUnifY.G795cnR3unif
#print axioms MidRunUnifY.zidB
#print axioms MidRunUnifY.zyB
#print axioms MidRunUnifY.small_r3U
