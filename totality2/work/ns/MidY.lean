/-
  ns/MidY.lean — T37 goal G795cnR3-S3d-14 (the s-weighted size at the midpoint): for Y(u) = sum_k s_k |u_k| over the
  box (s_k = |k_1| + |k_2| + |k_3|, ns/SW1), the midpoint m = (a + b)/2 has
      Y(m) <= (Y(a) + Y(b))/2                                       (y_mid)
  and, with the enstrophy bound E(u) <= Y(u)^2 (ns/EnsY.ens_y), a bound B >= (Y(a) + Y(b))/2 gives
      E(m) <= B^2                                                   (ens_mid)
  So along a run on which Y stays small (ns/MidRunYJ) every midpoint has small enstrophy, the condition the
  existence cell of G795cnR3 asks for.
  Lean 4 core plus ns/MidKeepW, ns/EnsY. Proofs by hand.
-/
import ns.MidKeepW
import ns.EnsY

namespace MidY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The s-weighted size Y(u). -/
def Yv (R : Nat) (u : K3 → V) : Q := lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)

theorem yv_nn (R : Nat) (u : K3 → V) : ratPos.nn (Yv R u) :=
  GridCoer.lsum_nn _ (fun q => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn _)) (box R)

/-- **Y of the midpoint is at most (Y_a + Y_b)/2.** -/
theorem y_mid (R : Nat) (a b : K3 → V) :
    ratPos.nn (A (M GalerkinCN.halfQ (A (Yv R a) (Yv R b))) (N (Yv R (GalerkinCN.mid a b)))) := by
  have hq : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ
      (A (M (SW1.sw q) (vabs (a q))) (M (SW1.sw q) (vabs (b q)))))
      (N (M (SW1.sw q) (vabs (GalerkinCN.mid a b q))))) := fun q _ =>
    nn_eq _ (M (SW1.sw q) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
        (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))))
      (by
        show A (M GalerkinCN.halfQ (A (M (SW1.sw q) (vabs (a q))) (M (SW1.sw q) (vabs (b q)))))
            (N (M (SW1.sw q) (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))
          = M (SW1.sw q) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
          (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
        generalize vabs (a q) = x
        generalize vabs (b q) = y
        generalize vabs (vadd (a q) (b q)) = s
        generalize vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))) = t
        generalize GalerkinCN.halfQ = f
        generalize SW1.sw q = w
        lib_ring)
      (ratPos.nn_mul _ _ (SW1.sw_nn q)
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn (vabs_add _ _)) (vabs_sc_le _ _ hf_nn)))
  have hs := lsum_le_mem _ _ (box R) hq
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ
      (fun q => A (M (SW1.sw q) (vabs (a q))) (M (SW1.sw q) (vabs (b q)))) (box R),
    LsumPerm.lsum_add (fun q => M (SW1.sw q) (vabs (a q))) (fun q => M (SW1.sw q) (vabs (b q))) (box R)] at hs
  exact hs

/-- **A bound B on (Y_a + Y_b)/2 bounds the enstrophy of the midpoint by B^2.** -/
theorem ens_mid (R : Nat) (a b : K3 → V) (B : Q)
    (hB : ratPos.nn (A B (N (M GalerkinCN.halfQ (A (Yv R a) (Yv R b)))))) :
    ratPos.nn (A (M B B) (N (enstrophy R (GalerkinCN.mid a b)))) := by
  have hy := y_mid R a b
  have hY0 := yv_nn R (GalerkinCN.mid a b)
  have hE := EnsY.ens_y R (GalerkinCN.mid a b)
  have hd : ratPos.nn (A B (N (Yv R (GalerkinCN.mid a b)))) :=
    nn_eq _ (A (A B (N (M GalerkinCN.halfQ (A (Yv R a) (Yv R b)))))
        (A (M GalerkinCN.halfQ (A (Yv R a) (Yv R b))) (N (Yv R (GalerkinCN.mid a b))))) (by
      generalize M GalerkinCN.halfQ (A (Yv R a) (Yv R b)) = c
      generalize Yv R (GalerkinCN.mid a b) = y
      lib_ring) (ratPos.nn_add _ _ hB hy)
  revert hE hd hY0
  show ratPos.nn (Yv R (GalerkinCN.mid a b)) →
    ratPos.nn (A (M (Yv R (GalerkinCN.mid a b)) (Yv R (GalerkinCN.mid a b))) (N (enstrophy R (GalerkinCN.mid a b)))) →
    ratPos.nn (A B (N (Yv R (GalerkinCN.mid a b)))) →
    ratPos.nn (A (M B B) (N (enstrophy R (GalerkinCN.mid a b))))
  generalize Yv R (GalerkinCN.mid a b) = y
  generalize enstrophy R (GalerkinCN.mid a b) = e
  intro hY0 hE hd
  exact nn_eq _ (A (A (M y y) (N e)) (A (M (A B (N y)) (A B (N y))) (M (A y y) (A B (N y))))) (by lib_ring)
    (ratPos.nn_add _ _ hE (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hd hd)
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hY0 hY0) hd)))

end MidY

#print axioms MidY.Yv
#print axioms MidY.yv_nn
#print axioms MidY.y_mid
#print axioms MidY.ens_mid
