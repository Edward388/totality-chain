/-
  ns/MidKeepW.lean — T37 goal G795cnR3-S2e (the midpoint Picard map keeps the weighted ball): with nu' = nu/2,
  D = sum |q|^2 |u_q|, W = sum |q|^4 |u_q| and Z = D_a + h nu' W_a, if the iterate b satisfies D_b + h nu' W_b <= 2 Z,
  the midpoint m = (a + b)/2 satisfies X_m <= K, and 16 C K <= nu' (C = 24), then the midpoint step m' = midNext a b
  satisfies nu' (D_m' + h nu' W_m') <= nu' (2 Z)                                                    (mid_keep_w)
  The proof: ns/MidBallW.mid_sum_w gives D_m' + h nu' W_m' <= Z + h S with S = sum |k|^2 |N(m)_k|; ns/NonlinW gives
  S <= 2C (2 D_m^2 + 2 X_m W_m) and ns/WCSK3.dxw gives D_m^2 <= X_m W_m, so S <= 8 C K W_m; and
  h nu' W_m <= h nu' (W_a + W_b)/2 <= 2 Z (wW_mid).
    wW, wW_nn, wW_mid   the |k|^4-weighted size and its midpoint bound
    mid_keep_w          the weighted ball is kept
  Lean 4 core plus ns/MidBallW, ns/MidKeep, ns/NonlinW, ns/WCSK3. Proofs by hand.
-/
import ns.MidBallW
import ns.MidKeep
import ns.NonlinW
import ns.WCSK3

namespace MidKeepW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The |k|^4-weighted Wiener size. -/
def wW (R : Nat) (u : K3 → V) : Q := lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R)

theorem wW_nn (R : Nat) (u : K3 → V) : ratPos.nn (wW R u) :=
  lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)))

/-- **W of the midpoint is at most (W_a + W_b)/2.** -/
theorem wW_mid (R : Nat) (a b : K3 → V) :
    ratPos.nn (A (M GalerkinCN.halfQ (A (wW R a) (wW R b))) (N (wW R (GalerkinCN.mid a b)))) := by
  have hq : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ
      (A (M (k2 q) (M (k2 q) (vabs (a q)))) (M (k2 q) (M (k2 q) (vabs (b q))))))
      (N (M (k2 q) (M (k2 q) (vabs (GalerkinCN.mid a b q)))))) := fun q _ =>
    nn_eq _ (M (M (k2 q) (k2 q)) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
        (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))))
      (by
        show A (M GalerkinCN.halfQ (A (M (k2 q) (M (k2 q) (vabs (a q)))) (M (k2 q) (M (k2 q) (vabs (b q))))))
            (N (M (k2 q) (M (k2 q) (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
          = M (M (k2 q) (k2 q)) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
          (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
        generalize vabs (a q) = x
        generalize vabs (b q) = y
        generalize vabs (vadd (a q) (b q)) = s
        generalize vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))) = t
        generalize GalerkinCN.halfQ = f
        generalize k2 q = w
        lib_ring)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (GridCoer.k2_nn q) (GridCoer.k2_nn q))
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn (vabs_add _ _)) (vabs_sc_le _ _ hf_nn)))
  have hs := lsum_le_mem _ _ (box R) hq
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ
      (fun q => A (M (k2 q) (M (k2 q) (vabs (a q)))) (M (k2 q) (M (k2 q) (vabs (b q))))) (box R),
    LsumPerm.lsum_add (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (fun q => M (k2 q) (M (k2 q) (vabs (b q)))) (box R)] at hs
  exact hs

/-- **The midpoint Picard map keeps the weighted ball.** -/
theorem mid_keep_w (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hK : ratPos.nn K) (a b : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a b)))))
    (hb : ratPos.nn (A (A (A (wD R a) (M (M h (M nu GalerkinCN.halfQ)) (wW R a))) (A (wD R a) (M (M h (M nu GalerkinCN.halfQ)) (wW R a)))) (N (A (wD R b) (M (M h (M nu GalerkinCN.halfQ)) (wW R b))))))
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) (A K K))))) :
    ratPos.nn (A (M (M nu GalerkinCN.halfQ) (A (A (wD R a) (M (M h (M nu GalerkinCN.halfQ)) (wW R a))) (A (wD R a) (M (M h (M nu GalerkinCN.halfQ)) (wW R a)))))
      (N (M (M nu GalerkinCN.halfQ) (A (wD R (midNext R h nu a b)) (M (M h (M nu GalerkinCN.halfQ)) (wW R (midNext R h nu a b))))))) := by
  have ms := MidBallW.mid_sum_w R h nu hh hnu a b
  have nl := NonlinW.nonlin_w R (GalerkinCN.mid a b) (MidContr.mid_supp0 R a b ha hb0)
  have dx := WCSK3.dxw R (GalerkinCN.mid a b)
  have wm := wW_mid R a b
  have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hDa := MidKeep.wD_nn R a
  have hDb := MidKeep.wD_nn R b
  have hWa := wW_nn R a
  have hWm := wW_nn R (GalerkinCN.mid a b)
  have hC : ratPos.nn (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) := c24_nn
  have hfn : ratPos.nn GalerkinCN.halfQ := hf_nn
  have h2 : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl
  unfold wX at hX
  unfold wD at hb hDa hDb ⊢
  unfold wW at hb wm hWa hWm ⊢
  generalize M nu GalerkinCN.halfQ = v at ms hb hsmall hv ⊢
  generalize M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one)) = C at nl hsmall hC
  generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = Da at ms hb hDa ⊢
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R) = Wa at ms hb wm hWa ⊢
  generalize lsumK (fun q => M (k2 q) (vabs (b q))) (box R) = Db at hb hDb
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (b q)))) (box R) = Wb at hb wm
  generalize lsumK (fun q => vabs (GalerkinCN.mid a b q)) (box R) = Xm at hX nl dx
  generalize lsumK (fun q => M (k2 q) (vabs (GalerkinCN.mid a b q))) (box R) = Dm at nl dx
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (GalerkinCN.mid a b q)))) (box R) = Wm at nl dx wm hWm
  generalize lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S at ms nl
  generalize lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R) = D' at ms ⊢
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R) = W' at ms ⊢
  generalize GalerkinCN.halfQ = f at wm hfn h2
  have hT : ratPos.nn (M h v) := ratPos.nn_mul _ _ hh hv
  have hZ : ratPos.nn (A Da (M (M h v) Wa)) := ratPos.nn_add _ _ hDa (ratPos.nn_mul _ _ hT hWa)
  have h8 : ratPos.nn (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))
  have h4 : ratPos.nn (A (A ratR.one ratR.one) (A ratR.one ratR.one)) := ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  have h8CK : ratPos.nn (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) K) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC h8) hK
  have z1 : M (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) K) (A (A Da (M (M h v) Wa)) (A Da (M (M h v) Wa)))) (A ratR.one (N (A f f)))
      = ratR.zero := by
    rw [h2]
    lib_ring
  exact nn_eq _ (A (A (A (A (A (A (A (M v (A (A (A Da (M (M h v) Wa)) (M h S)) (N (A D' (M (M h v) W')))))
      (M (A Da (M (M h v) Wa)) (A v (N (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) (A K K))))))
      (M (M v h) (A (M C (M (A ratR.one ratR.one) (A (A (M Dm Dm) (M Dm Dm)) (A (M Xm Wm) (M Xm Wm))))) (N S))))
      (M (M (M C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (M v h)) (A (M Xm Wm) (N (M Dm Dm)))))
      (M (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) (M h v)) Wm) (A K (N Xm))))
      (M (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) K) (M h v)) (A (M f (A Wa Wb)) (N Wm))))
      (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) K) (M f (A (A (A (A Da (M (M h v) Wa)) Da) Db)
        (A (A (A Da (M (M h v) Wa)) (A Da (M (M h v) Wa))) (N (A Db (M (M h v) Wb))))))))
      (M (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) K) (A (A Da (M (M h v) Wa)) (A Da (M (M h v) Wa)))) (A ratR.one (N (A f f)))))
    (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hv ms) (ratPos.nn_mul _ _ hZ hsmall))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hv hh) nl))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC h4) (ratPos.nn_mul _ _ hv hh)) dx))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC h8) hT) hWm) hX))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ h8CK hT) wm))
      (ratPos.nn_mul _ _ h8CK (ratPos.nn_mul _ _ hfn (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hZ hDa) hDb) hb))))
      (nn_eq _ ratR.zero z1 ratPos.nn_zero))

end MidKeepW

#print axioms MidKeepW.wW
#print axioms MidKeepW.wW_nn
#print axioms MidKeepW.wW_mid
#print axioms MidKeepW.mid_keep_w
