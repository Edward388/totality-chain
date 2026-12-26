/-
  ns/NonlinW.lean — T37 goal G795cnR3-S2b (the |k|^2-weighted Wiener bound of the nonlinearity): for a velocity u
  supported in the box, with X = sum |u_q|, D = sum |q|^2 |u_q| and W = sum |q|^4 |u_q| (l^1 component sizes vabs),
      sum_k |k|^2 |N(u)_k| <= 24 * 2 * (2 D^2 + 2 X W) = 96 (D^2 + X W)                               (nonlin_w)
  from the componentwise triad bound ns/NonlinBd.vbd_nonlin (as in ns/WienerImp.nonlin_sum), the weighted convolution
  bound ns/WConv.wconv with g = |q|_1 |u_q| (ns/NonlinSum.gw), sum |q|_1 |u_q| <= D (ns/AbsSq.wsum_le) and
  |q|^2 |q|_1 <= |q|^4 (ns/AbsSq.l1_le_k2). With D^2 <= X W this is 192 X W, absorbed by the dissipation h nu W once
  X is small: the weighted Wiener step of MidRunD.
    k2_gw_le, nonlin_w
  Lean 4 core plus ns/WienerImp, ns/WConv. Proofs by hand.
-/
import ns.WienerImp
import ns.WConv

namespace NonlinW
open LibRat LibRing GalerkinQ FlatV BdLip CxBd VsumBd NonlinBd ShiftSum VAbs WienerImp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|q|^2 (|q|_1 L_q) <= |q|^2 (|q|^2 L_q).** -/
theorem k2_gw_le (L : K3 → Q) (hL : ∀ q, ratPos.nn (L q)) (q : K3) :
    ratPos.nn (A (M (k2 q) (M (k2 q) (L q))) (N (M (k2 q) (NonlinSum.gw L q)))) := by
  rw [gw_eq]
  have t := ratPos.nn_mul _ _ (GridCoer.k2_nn q) (ratPos.nn_mul _ _ (AbsSq.l1_le_k2 q) (hL q))
  exact ShiftSum.nn_eq _ _ (by
    generalize k2 q = a
    generalize A (A (qAbs q.1) (qAbs q.2.1)) (qAbs q.2.2) = b
    generalize L q = l
    lib_ring) t

/-- **The weighted nonlinear bound: sum |k|^2 |N_k| <= 96 (D^2 + X W).** -/
theorem nonlin_w (R : Nat) (u : K3 → V) (hs : ∀ q, inBox R q = false → vabs (u q) = ratR.zero) :
    ratPos.nn (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (M (A ratR.one ratR.one)
        (A (A (M (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))) (M (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))))
          (A (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R))) (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R)))))))
      (N (lsumK (fun k => M (k2 k) (vabs (nonlin R u k))) (box R)))) := by
  have hL : ∀ p, ratPos.nn (vabs (u p)) := fun p => vabs_nn (u p)
  have hu : ∀ p, VBd (u p) (vabs (u p)) := fun p => vbd_vabs (u p)
  have hk := fun q => GridCoer.k2_nn q
  -- t1: sum |k|^2 |N_k| <= 24 sum |k|^2 S_k
  have t1 : ratPos.nn (A (lsumK (fun k => M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (M (k2 k) (qsum (box R) (triB (fun q => vabs (u q)) k)))) (box R)) (N (lsumK (fun k => M (k2 k) (vabs (nonlin R u k))) (box R)))) := by
    apply lsum_le_mem
    intro k hk'
    have hk2 : k2 k ≠ zeroQ := ProjDiv.k2_nz k (HalfBasis.k_nz R k (box_in R k hk'))
    have v := vabs_le _ _ (vbd_nonlin R u (fun q => vabs (u q)) hu hL k hk2)
    have w := ratPos.nn_mul _ _ (hk k) v
    exact ShiftSum.nn_eq _ _ (by
      generalize qsum (box R) (triB (fun q => vabs (u q)) k) = S
      generalize vabs (nonlin R u k) = T
      generalize k2 k = a
      lib_ring) w
  rw [lsum_mul] at t1
  -- t2: |k|^2 S_k = |k|^2 I_k + |k|^2 I_k
  have t2 : lsumK (fun k => M (k2 k) (qsum (box R) (triB (fun q => vabs (u q)) k))) (box R) = A (lsumK (fun k => M (k2 k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R)) (lsumK (fun k => M (k2 k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R)) := by
    rw [← WConv.lsum_add2]
    apply lsum_congr
    intro k
    show M (k2 k) (qsum (box R) (triB (fun q => vabs (u q)) k)) = _
    rw [qsum_lsum, lsum_congr _ (fun p => A (M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p)))
        (M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p)))) (fun p => NonlinSum.triB_eq (fun q => vabs (u q)) k p) (box R),
      WConv.lsum_add2]
    generalize lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R) = z
    generalize k2 k = a
    lib_ring
  rw [t2] at t1
  -- t3: the weighted convolution bound with g = gw
  have t3 : ratPos.nn (A (A (M (lsumK (fun p => A (M (k2 p) (vabs (u p))) (M (k2 p) (vabs (u p)))) (box R)) (lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R))) (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => A (M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q)) (M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q))) (box R)))) (N (lsumK (fun k => M (k2 k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R)))) :=
    WConv.wconv R (fun q => vabs (u q)) (NonlinSum.gw (fun q => vabs (u q))) hL (NonlinSum.gw_nn _ hL) (NonlinSum.gw_supp R _ hs)
  -- t4: sum gw <= D
  have t4 : ratPos.nn (A (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) (N (lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R)))) := by
    rw [lsum_congr (NonlinSum.gw (fun q => vabs (u q)))
      (fun q => M (A (A (qAbs q.1) (qAbs q.2.1)) (qAbs q.2.2)) (vabs (u q))) (gw_eq _) (box R)]
    exact AbsSq.wsum_le (fun q => vabs (u q)) hL (box R)
  -- t5: sum (|q|^2 gw + |q|^2 gw) <= W + W
  have t5 : ratPos.nn (A (A (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R))) (N (lsumK (fun q => A (M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q)) (M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q))) (box R)))) := by
    rw [← WConv.lsum_add2]
    apply lsum_le
    intro q
    have a := k2_gw_le (fun q => vabs (u q)) hL q
    exact ShiftSum.nn_eq _ _ (by
      generalize M (k2 q) (M (k2 q) (vabs (u q))) = x
      generalize M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q) = y
      lib_ring) (ratPos.nn_add _ _ a a)
  have e6 : lsumK (fun p => A (M (k2 p) (vabs (u p))) (M (k2 p) (vabs (u p)))) (box R) = A (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) := WConv.lsum_add2 _ _ (box R)
  rw [e6] at t3
  have hX := lsum_nn _ hL (box R)
  have hD := lsum_nn _ (fun q => ratPos.nn_mul _ _ (hk q) (hL q)) (box R)
  have c24 : ratPos.nn (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) := c24_nn
  revert t1 t3 t4 t5 hX hD c24
  generalize lsumK (fun k => M (k2 k) (vabs (nonlin R u k))) (box R) = T
  generalize lsumK (fun k => M (k2 k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R) = J
  generalize lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R) = Gs
  generalize lsumK (fun q => A (M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q)) (M (k2 q) (NonlinSum.gw (fun q => vabs (u q)) q))) (box R) = Hs
  generalize lsumK (fun q => vabs (u q)) (box R) = Xs
  generalize lsumK (fun q => M (k2 q) (vabs (u q))) (box R) = Ds
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R) = Ws
  generalize M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one)) = c
  intro t1 t3 t4 t5 hX hD hc
  have h2 : ratPos.nn (M c (A ratR.one ratR.one)) := ratPos.nn_mul _ _ hc (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  exact ShiftSum.nn_eq _ (A (A (A (M c (A J J)) (N T)) (M (M c (A ratR.one ratR.one))
      (A (A (M (A Ds Ds) Gs) (M Xs Hs)) (N J))))
      (A (M (M c (A ratR.one ratR.one)) (M (A Ds Ds) (A Ds (N Gs))))
        (M (M c (A ratR.one ratR.one)) (M Xs (A (A Ws Ws) (N Hs)))))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 (ratPos.nn_mul _ _ h2 t3))
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h2 (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hD hD) t4))
        (ratPos.nn_mul _ _ h2 (ratPos.nn_mul _ _ hX t5))))

end NonlinW

#print axioms NonlinW.k2_gw_le
#print axioms NonlinW.nonlin_w
