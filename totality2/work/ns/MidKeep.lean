/-
  ns/MidKeep.lean — T37 goal G795cnB-S6e2d (the midpoint Picard map keeps a ball): with nu' = nu/2 and
  Z = X_a + h nu' D_a, if the iterate b satisfies X_b + h nu' D_b <= 2 Z and 48 (4 Z) <= nu', then the midpoint step
  m' = midNext a b satisfies nu' (X_m' + h nu' D_m') <= nu' (2 Z). The proof: ns/MidBall.mid_sum gives
  X_m' + h nu' D_m' <= Z + h S_N, the nonlinearity bound S_N <= 48 X_m D_m (ns/WienerImp.nonlin_sum) holds at the
  midpoint m = (a + b)/2, and X_m <= (X_a + X_b)/2 <= 2 Z, h nu' D_m <= h nu' (D_a + D_b)/2 <= 2 Z.
    wX_mid, wD_mid   the sizes of the midpoint
    mid_keep         the ball is kept
  Lean 4 core plus ns/MidBall, ns/MidContr. Proofs by hand.
-/
import ns.MidBall
import ns.MidContr

namespace MidKeep
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **X of the midpoint is at most (X_a + X_b)/2.** -/
theorem wX_mid (R : Nat) (a b : K3 → V) :
    ratPos.nn (A (M GalerkinCN.halfQ (A (wX R a) (wX R b))) (N (wX R (GalerkinCN.mid a b)))) := by
  have hq : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ (A (vabs (a q)) (vabs (b q))))
      (N (vabs (GalerkinCN.mid a b q)))) := fun q _ =>
    nn_eq _ (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
        (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
      (by
        show A (M GalerkinCN.halfQ (A (vabs (a q)) (vabs (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))
          = A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
          (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))
        generalize vabs (a q) = x
        generalize vabs (b q) = y
        generalize vabs (vadd (a q) (b q)) = s
        generalize vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))) = t
        generalize GalerkinCN.halfQ = f
        lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn (vabs_add _ _)) (vabs_sc_le _ _ hf_nn))
  have hs := lsum_le_mem _ _ (box R) hq
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ (fun q => A (vabs (a q)) (vabs (b q))) (box R),
    LsumPerm.lsum_add (fun q => vabs (a q)) (fun q => vabs (b q)) (box R)] at hs
  exact hs

/-- **D of the midpoint is at most (D_a + D_b)/2.** -/
theorem wD_mid (R : Nat) (a b : K3 → V) :
    ratPos.nn (A (M GalerkinCN.halfQ (A (wD R a) (wD R b))) (N (wD R (GalerkinCN.mid a b)))) := by
  have hq : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ (A (M (k2 q) (vabs (a q))) (M (k2 q) (vabs (b q)))))
      (N (M (k2 q) (vabs (GalerkinCN.mid a b q))))) := fun q _ =>
    nn_eq _ (M (k2 q) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
        (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))))
      (by
        show A (M GalerkinCN.halfQ (A (M (k2 q) (vabs (a q))) (M (k2 q) (vabs (b q)))))
            (N (M (k2 q) (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))))))
          = M (k2 q) (A (M GalerkinCN.halfQ (A (A (vabs (a q)) (vabs (b q))) (N (vabs (vadd (a q) (b q))))))
          (A (M GalerkinCN.halfQ (vabs (vadd (a q) (b q)))) (N (vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q)))))))
        generalize vabs (a q) = x
        generalize vabs (b q) = y
        generalize vabs (vadd (a q) (b q)) = s
        generalize vabs (vsc GalerkinCN.halfQ (vadd (a q) (b q))) = t
        generalize GalerkinCN.halfQ = f
        generalize k2 q = w
        lib_ring)
      (ratPos.nn_mul _ _ (GridCoer.k2_nn q)
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn (vabs_add _ _)) (vabs_sc_le _ _ hf_nn)))
  have hs := lsum_le_mem _ _ (box R) hq
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ (fun q => A (M (k2 q) (vabs (a q))) (M (k2 q) (vabs (b q)))) (box R),
    LsumPerm.lsum_add (fun q => M (k2 q) (vabs (a q))) (fun q => M (k2 q) (vabs (b q))) (box R)] at hs
  exact hs

theorem wX_nn (R : Nat) (u : K3 → V) : ratPos.nn (wX R u) := lsum_nn_mem _ (box R) (fun _ _ => vabs_nn _)

theorem wD_nn (R : Nat) (u : K3 → V) : ratPos.nn (wD R u) :=
  lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _))

/-- **The midpoint Picard map keeps the ball.** -/
theorem mid_keep (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hb : ratPos.nn (A (A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))
        (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))))
      (N (A (wX R b) (M (M h (M nu GalerkinCN.halfQ)) (wD R b))))))
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))) (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))))
        (A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))) (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a))))))))) :
    ratPos.nn (A (M (M nu GalerkinCN.halfQ) (A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))
        (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))))
      (N (M (M nu GalerkinCN.halfQ) (A (wX R (midNext R h nu a b))
        (M (M h (M nu GalerkinCN.halfQ)) (wD R (midNext R h nu a b))))))) := by
  have ms := MidBall.mid_sum R h nu hh hnu a b
  have ns := nonlin_sum R (GalerkinCN.mid a b) (MidContr.mid_supp0 R a b ha hb0)
  have xm := wX_mid R a b
  have dm := wD_mid R a b
  have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hXa := wX_nn R a
  have hXb := wX_nn R b
  have hDa := wD_nn R a
  have hDb := wD_nn R b
  have hXm := wX_nn R (GalerkinCN.mid a b)
  have c48n : ratPos.nn c48 := c48_nn'
  have hfn : ratPos.nn GalerkinCN.halfQ := hf_nn
  have h2 : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl
  unfold wX at ms xm hb hsmall hXa hXb hXm ⊢
  unfold wD at ms dm hb hsmall hDa hDb ⊢
  generalize M nu GalerkinCN.halfQ = v at ms hb hsmall hv ⊢
  generalize lsumK (fun q => vabs (a q)) (box R) = Xa at ms xm hb hsmall hXa ⊢
  generalize lsumK (fun q => vabs (b q)) (box R) = Xb at xm hb hXb ⊢
  generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = Da at ms dm hb hsmall hDa ⊢
  generalize lsumK (fun q => M (k2 q) (vabs (b q))) (box R) = Db at dm hb hDb ⊢
  generalize lsumK (fun q => vabs (GalerkinCN.mid a b q)) (box R) = Xm at ns xm hXm
  generalize lsumK (fun q => M (k2 q) (vabs (GalerkinCN.mid a b q))) (box R) = Dm at ns dm
  generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R) = S at ms ns
  generalize lsumK (fun q => vabs (midNext R h nu a b q)) (box R) = X' at ms ⊢
  generalize lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R) = D' at ms ⊢
  generalize GalerkinCN.halfQ = f at xm dm hfn h2
  generalize c48 = C at ns hsmall c48n
  -- Z >= 0, Z - Xa >= 0, Z - h v Da >= 0, 2Z - Xb >= 0, 2Z - h v Db >= 0 (Z = Xa + h v Da)
  have hE : ratPos.nn (M (M h v) Da) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hv) hDa
  have hEb : ratPos.nn (M (M h v) Db) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hv) hDb
  have hZ : ratPos.nn (A Xa (M (M h v) Da)) := ratPos.nn_add _ _ hXa hE
  -- 2Z - Xm >= 0
  have z1 : M (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (A ratR.one (N (A f f))) = ratR.zero := by
    rw [h2]
    lib_ring
  have p1 : ratPos.nn (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N Xm)) :=
    nn_eq _ (A (A (A (A (A (A (M f (A Xa Xb)) (N Xm)) (M f (M (M h v) Da)))
        (M f (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (A Xb (M (M h v) Db))))))
        (M f (M (M h v) Db))) (M f (A Xa (M (M h v) Da))))
        (M (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (A ratR.one (N (A f f))))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ xm
        (ratPos.nn_mul _ _ hfn hE)) (ratPos.nn_mul _ _ hfn hb)) (ratPos.nn_mul _ _ hfn hEb)) (ratPos.nn_mul _ _ hfn hZ))
        (nn_eq _ ratR.zero z1 ratPos.nn_zero))
  -- 2Z - h v Dm >= 0
  have p2 : ratPos.nn (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (M (M h v) Dm))) :=
    nn_eq _ (A (A (A (A (A (M (M h v) (A (M f (A Da Db)) (N Dm))) (M f Xa))
        (M f (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (A Xb (M (M h v) Db))))))
        (M f Xb)) (M f (A Xa (M (M h v) Da))))
        (M (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (A ratR.one (N (A f f))))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hv) dm) (ratPos.nn_mul _ _ hfn hXa)) (ratPos.nn_mul _ _ hfn hb))
        (ratPos.nn_mul _ _ hfn hXb)) (ratPos.nn_mul _ _ hfn hZ))
        (nn_eq _ ratR.zero z1 ratPos.nn_zero))
  exact nn_eq _ (A (A (A (M v (A (A (A Xa (M (M h v) Da)) (M h S)) (N (A X' (M (M h v) D')))))
      (M (M v h) (A (M C (M Xm Dm)) (N S))))
      (M C (A (M (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N Xm)) (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))))
        (M Xm (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (M (M h v) Dm)))))))
      (M (A Xa (M (M h v) Da)) (A v (N (M C (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da)))
        (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))))))))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hv ms)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hv hh) ns))
      (ratPos.nn_mul _ _ c48n (ratPos.nn_add _ _ (ratPos.nn_mul _ _ p1 (ratPos.nn_add _ _ hZ hZ))
        (ratPos.nn_mul _ _ hXm p2))))
      (ratPos.nn_mul _ _ hZ hsmall))

end MidKeep

#print axioms MidKeep.wX_mid
#print axioms MidKeep.wD_mid
#print axioms MidKeep.wX_nn
#print axioms MidKeep.wD_nn
#print axioms MidKeep.mid_keep
