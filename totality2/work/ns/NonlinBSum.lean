/-
  ns/NonlinBSum.lean — T37 goal G795cnB-S6b1 (the l^1 size of the bilinear form): for v supported in the box,
      sum_{k in box} |B(u, v)_k| <= 48 X_u D_v,     X_u = sum |u_k|,   D_v = sum |k|^2 |v_k|,
  the two-argument form of ns/WienerImp.nonlin_sum (B = ns/NonlinB.nonlinB, N(u) = B(u, u)), from
  ns/NonlinB.vbd_nonlinB, ns/NonlinSum2.sum_le2 and ns/AbsSq.wsum_le. Used for the contraction of the Picard
  iteration of the implicit step (N(a) - N(b) = B(a - b, a) + B(b, a - b)).
    nonlinB_sum      the statement
  Lean 4 core plus ns/WienerImp, ns/NonlinSum2. Proofs by hand.
-/
import ns.WienerImp
import ns.NonlinSum2

namespace NonlinBSum
open LibRat LibRing GalerkinQ FlatV BdLip CxBd VsumBd NonlinBd ShiftSum VAbs WienerImp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The l^1 size of the bilinear form over the box is at most 48 X_u D_v.** -/
theorem nonlinB_sum (R : Nat) (u v : K3 → V) (hs : ∀ q, inBox R q = false → vabs (v q) = ratR.zero) :
    ratPos.nn (A (M c48 (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (k2 q) (vabs (v q))) (box R))))
      (N (lsumK (fun k => vabs (NonlinB.nonlinB R u v k)) (box R)))) := by
  have hL : ∀ p, ratPos.nn (vabs (u p)) := fun p => vabs_nn (u p)
  have hLv : ∀ p, ratPos.nn (vabs (v p)) := fun p => vabs_nn (v p)
  have hu : ∀ p, VBd (u p) (vabs (u p)) := fun p => vbd_vabs (u p)
  have hv : ∀ p, VBd (v p) (vabs (v p)) := fun p => vbd_vabs (v p)
  have t1 : ratPos.nn (A (lsumK (fun k => M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (qsum (box R) (NonlinB.triB2 (fun q => vabs (u q)) (fun q => vabs (v q)) k))) (box R))
      (N (lsumK (fun k => vabs (NonlinB.nonlinB R u v k)) (box R)))) := by
    apply lsum_le_mem
    intro k hk
    have hk2 : k2 k ≠ zeroQ := ProjDiv.k2_nz k (HalfBasis.k_nz R k (box_in R k hk))
    have hvb := vabs_le _ _ (NonlinB.vbd_nonlinB R u v (fun q => vabs (u q)) (fun q => vabs (v q)) hu hv hLv k hk2)
    exact ShiftSum.nn_eq _ _ (by
      generalize qsum (box R) (NonlinB.triB2 (fun q => vabs (u q)) (fun q => vabs (v q)) k) = S
      generalize vabs (NonlinB.nonlinB R u v k) = T
      lib_ring) hvb
  have t2 := NonlinSum2.sum_le2 R (fun q => vabs (u q)) (fun q => vabs (v q)) hL hLv hs
  have t3 : ratPos.nn (A (lsumK (fun q => M (k2 q) (vabs (v q))) (box R))
      (N (lsumK (NonlinSum.gw (fun q => vabs (v q))) (box R)))) := by
    rw [lsum_congr (NonlinSum.gw (fun q => vabs (v q)))
      (fun q => M (A (A (qAbs q.1) (qAbs q.2.1)) (qAbs q.2.2)) (vabs (v q))) (gw_eq _) (box R)]
    exact AbsSq.wsum_le (fun q => vabs (v q)) hLv (box R)
  have hX := lsum_nn _ hL (box R)
  rw [lsum_mul] at t1
  unfold c48
  exact ShiftSum.nn_eq _ (A (A (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (lsumK (fun k => qsum (box R) (NonlinB.triB2 (fun q => vabs (u q)) (fun q => vabs (v q)) k)) (box R)))
        (N (lsumK (fun k => vabs (NonlinB.nonlinB R u v k)) (box R))))
      (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one)))
        (A (A (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (NonlinSum.gw (fun q => vabs (v q))) (box R)))
          (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (NonlinSum.gw (fun q => vabs (v q))) (box R))))
          (N (lsumK (fun k => qsum (box R) (NonlinB.triB2 (fun q => vabs (u q)) (fun q => vabs (v q)) k)) (box R))))))
      (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one)
        (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A ratR.one ratR.one))
        (M (lsumK (fun q => vabs (u q)) (box R))
          (A (lsumK (fun q => M (k2 q) (vabs (v q))) (box R)) (N (lsumK (NonlinSum.gw (fun q => vabs (v q))) (box R)))))))
    (by
      generalize lsumK (fun k => qsum (box R) (NonlinB.triB2 (fun q => vabs (u q)) (fun q => vabs (v q)) k)) (box R) = S
      generalize lsumK (fun k => vabs (NonlinB.nonlinB R u v k)) (box R) = T
      generalize lsumK (fun q => vabs (u q)) (box R) = X
      generalize lsumK (NonlinSum.gw (fun q => vabs (v q))) (box R) = G
      generalize lsumK (fun q => M (k2 q) (vabs (v q))) (box R) = D
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ t1 (ratPos.nn_mul _ _ c24_nn t2))
      (ratPos.nn_mul _ _ c48_nn' (ratPos.nn_mul _ _ hX t3)))

end NonlinBSum

#print axioms NonlinBSum.nonlinB_sum
