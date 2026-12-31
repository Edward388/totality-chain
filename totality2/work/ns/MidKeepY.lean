/-
  ns/MidKeepY.lean — T37 goal G795cnR3-S3d-6 (the midpoint Picard map keeps the s-weighted ball): with nu' = nu/2,
  s(k) = |k1| + |k2| + |k3|, Y = sum s |u_q|, T = sum s |q|^2 |u_q| and Z0 = Y_a + h nu' T_a, if the iterate b
  satisfies Y_b + h nu' T_b <= 2 Z0, the midpoint m = (a + b)/2 satisfies X_m <= K, and 24 C K <= nu' (C = 24), then
  the midpoint step m' = midNext a b satisfies nu' (Y_m' + h nu' T_m') <= nu' (2 Z0)                    (mid_keep_y)
  The proof: ns/MidBallY.mid_sum_y gives Y_m' + h nu' T_m' <= Z0 + h S with S = sum s |N(m)_k|; ns/NonlinY gives
  S <= 2C (Y_m^2 + X_m Z_m), ns/SWZT gives Y_m^2 <= X_m Z_m and Z_m <= 3 T_m, so S <= 12 C K T_m; and
  h nu' T_m <= h nu' (T_a + T_b)/2 <= 3 Z0 / 2 (tT_mid). One exact linear combination closes it.
    wT, wT_nn, tT_mid   the s |k|^2-weighted size and its midpoint bound
    mid_keep_y          the s-weighted ball is kept
  Lean 4 core plus ns/MidBallY, ns/NonlinY, ns/SWZT. Proofs by hand.
-/
import ns.MidBallY
import ns.NonlinY
import ns.SWZT

namespace MidKeepY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The s |k|^2-weighted Wiener size. -/
def wT (R : Nat) (u : K3 → V) : Q := lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (u q)))) (box R)

theorem wT_nn (R : Nat) (u : K3 → V) : ratPos.nn (wT R u) :=
  lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)))

theorem wY_nn (R : Nat) (u : K3 → V) : ratPos.nn (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)) :=
  lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn _))

theorem wZ_nn (R : Nat) (u : K3 → V) : ratPos.nn (lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R)) :=
  lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn _)))

/-- **T of the midpoint is at most (T_a + T_b)/2.** -/
theorem tT_mid (R : Nat) (a b : K3 → V) :
    ratPos.nn (A (M GalerkinCN.halfQ (A (wT R a) (wT R b))) (N (wT R (GalerkinCN.mid a b)))) := by
  have hq : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ
      (A (M (SW1.sw q) (M (k2 q) (vabs (a q)))) (M (SW1.sw q) (M (k2 q) (vabs (b q))))))
      (N (M (SW1.sw q) (M (k2 q) (vabs (GalerkinCN.mid a b q)))))) := fun q _ =>
    nn_eq _ (M (M (SW1.sw q) (k2 q)) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
        (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))))
      (by
        show A (M GalerkinCN.halfQ (A (M (SW1.sw q) (M (k2 q) (vabs (a q)))) (M (SW1.sw q) (M (k2 q) (vabs (b q))))))
            (N (M (SW1.sw q) (M (k2 q) (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
          = M (M (SW1.sw q) (k2 q)) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
          (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
        generalize vabs (a q) = x
        generalize vabs (b q) = y
        generalize vabs (vadd (a q) (b q)) = s
        generalize vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))) = t
        generalize GalerkinCN.halfQ = f
        generalize SW1.sw q = s0
        generalize k2 q = w
        lib_ring)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (SW1.sw_nn q) (GridCoer.k2_nn q))
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn (vabs_add _ _)) (vabs_sc_le _ _ hf_nn)))
  have hs := lsum_le_mem _ _ (box R) hq
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ
      (fun q => A (M (SW1.sw q) (M (k2 q) (vabs (a q)))) (M (SW1.sw q) (M (k2 q) (vabs (b q))))) (box R),
    LsumPerm.lsum_add (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (fun q => M (SW1.sw q) (M (k2 q) (vabs (b q)))) (box R)] at hs
  exact hs

/-- **The midpoint Picard map keeps the s-weighted ball.** -/
theorem mid_keep_y (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hK : ratPos.nn K) (a b : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a b)))))
    (hb : ratPos.nn (A (A (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R)))) (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R))))) (N (A (lsumK (fun q => M (SW1.sw q) (vabs (b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (b q)))) (box R)))))))
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (A K K))))) :
    ratPos.nn (A (M (M nu GalerkinCN.halfQ) (A (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R)))) (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R))))))
      (N (M (M nu GalerkinCN.halfQ) (A (lsumK (fun q => M (SW1.sw q) (vabs ((midNext R h nu a b) q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs ((midNext R h nu a b) q)))) (box R))))))) := by
  have ms := MidBallY.mid_sum_y R h nu hh hnu a b
  have nl := NonlinY.nonlin_y R (GalerkinCN.mid a b) (MidContr.mid_supp0 R a b ha hb0)
  have yz := SWZT.yxz R (GalerkinCN.mid a b)
  have zt := SWZT.z_le_t R (GalerkinCN.mid a b)
  have tm := tT_mid R a b
  have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hYa := wY_nn R a
  have hYb := wY_nn R b
  have hTa := wT_nn R a
  have hZm := wZ_nn R (GalerkinCN.mid a b)
  have hC : ratPos.nn (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) := c24_nn
  have hfn : ratPos.nn GalerkinCN.halfQ := hf_nn
  have h2 : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl
  have h1 : ratPos.nn ratR.one := ex_one_nn
  have hT2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ h1 h1
  have hT4 : ratPos.nn (A (A ratR.one ratR.one) (A ratR.one ratR.one)) := ratPos.nn_add _ _ hT2 hT2
  have hT12 : ratPos.nn (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) := ratPos.nn_add _ _ hT4 (ratPos.nn_add _ _ hT4 hT4)
  unfold wX at hX
  unfold wT at tm hTa
  generalize (M nu GalerkinCN.halfQ) = v at ms hb hsmall hv ⊢
  generalize (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) = C at nl hsmall hC
  generalize lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R) = Ya at ms hb hYa ⊢
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R) = Ta at ms hb tm hTa ⊢
  generalize lsumK (fun q => M (SW1.sw q) (vabs (b q))) (box R) = Yb at hb hYb
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (b q)))) (box R) = Tb at hb tm
  generalize lsumK (fun q => vabs ((GalerkinCN.mid a b) q)) (box R) = Xm at hX nl yz
  generalize lsumK (fun q => M (SW1.sw q) (vabs ((GalerkinCN.mid a b) q))) (box R) = Ym at nl yz
  generalize lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs ((GalerkinCN.mid a b) q)))) (box R) = Zm at nl yz zt hZm
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs ((GalerkinCN.mid a b) q)))) (box R) = Tm at zt tm
  generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S at ms nl
  generalize lsumK (fun q => M (SW1.sw q) (vabs ((midNext R h nu a b) q))) (box R) = Yp at ms ⊢
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs ((midNext R h nu a b) q)))) (box R) = Tp at ms ⊢
  generalize GalerkinCN.halfQ = f at tm hfn h2
  have hT : ratPos.nn (M h v) := ratPos.nn_mul _ _ hh hv
  have hZ : ratPos.nn (A Ya (M (M h v) Ta)) := ratPos.nn_add _ _ hYa (ratPos.nn_mul _ _ hT hTa)
  have hCK : ratPos.nn (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K f)) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC hT12) (ratPos.nn_mul _ _ hK hfn)
  have z1 : M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (A (A Ya (M (M h v) Ta)) (A Ya (M (M h v) Ta))))) (A ratR.one (N (A f f))) = ratR.zero := by
    rw [h2]
    lib_ring
  exact ShiftSum.nn_eq _ (A (A (A (A (A (A (A (A (A (A
      (M v (A (A (A Ya (M (M h v) Ta)) (M h S)) (N (A Yp (M (M h v) Tp)))))
      (M (M v h) (A (M (M C (A ratR.one ratR.one)) (A (M Ym Ym) (M Xm Zm))) (N S))))
      (M (M (M C (A ratR.one ratR.one)) (M v h)) (A (M Xm Zm) (N (M Ym Ym)))))
      (M (M (M (M C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (M v h)) Zm) (A K (N Xm))))
      (M (M (M C (A (A ratR.one ratR.one) (A ratR.one ratR.one))) (M (M v h) K)) (A (M (A (A ratR.one ratR.one) ratR.one) Tm) (N Zm))))
      (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M v h) K)) (A (M f (A Ta Tb)) (N Tm))))
      (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K f)) (A (A (A Ya (M (M h v) Ta)) (A Ya (M (M h v) Ta))) (N (A Yb (M (M h v) Tb))))))
      (M (A Ya (M (M h v) Ta)) (A v (N (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (A K K))))))
      (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K f)) (A Ya (M (M h v) Ta))))
      (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K f)) (A Ya Yb)))
      (M (M (M C (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (A (A Ya (M (M h v) Ta)) (A Ya (M (M h v) Ta))))) (A ratR.one (N (A f f)))))
    (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ hv ms)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hv hh) nl))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC hT2) (ratPos.nn_mul _ _ hv hh)) yz))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC hT4) (ratPos.nn_mul _ _ hv hh)) hZm) hX))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC hT4) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hv hh) hK)) zt))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hC hT12) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hv hh) hK)) tm))
      (ratPos.nn_mul _ _ hCK hb))
      (ratPos.nn_mul _ _ hZ hsmall))
      (ratPos.nn_mul _ _ hCK hZ))
      (ratPos.nn_mul _ _ hCK (ratPos.nn_add _ _ hYa hYb)))
      (ShiftSum.nn_eq _ ratR.zero z1 ratPos.nn_zero))

end MidKeepY

#print axioms MidKeepY.wT
#print axioms MidKeepY.wT_nn
#print axioms MidKeepY.wY_nn
#print axioms MidKeepY.wZ_nn
#print axioms MidKeepY.tT_mid
#print axioms MidKeepY.mid_keep_y
