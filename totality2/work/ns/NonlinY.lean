/-
  ns/NonlinY.lean — T37 goal G795cnR3-S3d-3 (the s-weighted Wiener bound of the nonlinearity, Y chain): for a velocity
  u supported in the box, with X = sum |u_q|, Y = sum s(q) |u_q| and Z = sum s(q)^2 |u_q| (s the l1 weight of ns/SW1),
      sum_k s(k) |N(u)_k| <= 24 * 2 * (Y^2 + X Z)                                                       (nonlin_y)
  from the componentwise triad bound (as in ns/NonlinW.nonlin_w), the s-weighted convolution bound ns/SConv.sconv
  with g = gw = s |u| (ns/SW2.gw_sw: sum gw = Y and sum s gw = Z exactly). Z is absorbed by the dissipation
  h nu |k|^2 >= h nu s^2 / 3 (ns/SW1.sw_sq_le) once X is small: the s-weighted step of the Y chain.
    nonlin_y
  Lean 4 core plus ns/NonlinW, ns/SConv, ns/SW2. Proofs by hand.
-/
import ns.NonlinW
import ns.SConv
import ns.SW2

namespace NonlinY
open LibRat LibRing GalerkinQ FlatV BdLip CxBd VsumBd NonlinBd ShiftSum VAbs WienerImp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The s-weighted nonlinear bound: sum s(k) |N_k| <= 48 (Y^2 + X Z).** -/
theorem nonlin_y (R : Nat) (u : K3 → V) (hs : ∀ q, inBox R q = false → vabs (u q) = ratR.zero) :
    ratPos.nn (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A ratR.one ratR.one))
        (A (M (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)) (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)))
          (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R)))))
      (N (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R u k))) (box R)))) := by
  have hL : ∀ p, ratPos.nn (vabs (u p)) := fun p => vabs_nn (u p)
  have hu : ∀ p, VBd (u p) (vabs (u p)) := fun p => vbd_vabs (u p)
  -- t1: sum |k|^2 |N_k| <= 24 sum |k|^2 S_k
  have t1 : ratPos.nn (A (lsumK (fun k => M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (M (SW1.sw k) (qsum (box R) (triB (fun q => vabs (u q)) k)))) (box R)) (N (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R u k))) (box R)))) := by
    apply lsum_le_mem
    intro k hk'
    have hk2 : k2 k ≠ zeroQ := ProjDiv.k2_nz k (HalfBasis.k_nz R k (box_in R k hk'))
    have v := vabs_le _ _ (vbd_nonlin R u (fun q => vabs (u q)) hu hL k hk2)
    have w := ratPos.nn_mul _ _ (SW1.sw_nn k) v
    exact ShiftSum.nn_eq _ _ (by
      generalize qsum (box R) (triB (fun q => vabs (u q)) k) = S
      generalize vabs (nonlin R u k) = T
      generalize SW1.sw k = a
      lib_ring) w
  rw [lsum_mul] at t1
  -- t2: |k|^2 S_k = |k|^2 I_k + |k|^2 I_k
  have t2 : lsumK (fun k => M (SW1.sw k) (qsum (box R) (triB (fun q => vabs (u q)) k))) (box R) = A (lsumK (fun k => M (SW1.sw k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R)) (lsumK (fun k => M (SW1.sw k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R)) := by
    rw [← WConv.lsum_add2]
    apply lsum_congr
    intro k
    show M (SW1.sw k) (qsum (box R) (triB (fun q => vabs (u q)) k)) = _
    rw [qsum_lsum, lsum_congr _ (fun p => A (M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p)))
        (M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p)))) (fun p => NonlinSum.triB_eq (fun q => vabs (u q)) k p) (box R),
      WConv.lsum_add2]
    generalize lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R) = z
    generalize SW1.sw k = a
    lib_ring
  rw [t2] at t1
  -- t3: the s-weighted convolution bound with g = gw
  have t3 := SConv.sconv R (fun q => vabs (u q)) (NonlinSum.gw (fun q => vabs (u q))) hL (NonlinSum.gw_nn _ hL)
    (NonlinSum.gw_supp R _ hs)
  have t4 : lsumK (NonlinSum.gw (fun q => vabs (u q))) (box R) = lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R) :=
    lsum_congr _ _ (SW2.gw_sw _) (box R)
  have t5 : lsumK (fun q => M (SW1.sw q) (NonlinSum.gw (fun q => vabs (u q)) q)) (box R)
      = lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R) :=
    lsum_congr _ _ (fun q => by rw [SW2.gw_sw]) (box R)
  rw [t4, t5] at t3
  have c24 : ratPos.nn (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) := c24_nn
  revert t1 t3 c24
  generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R u k))) (box R) = T
  generalize lsumK (fun k => M (SW1.sw k) (lsumK (fun p => M (vabs (u p)) (NonlinSum.gw (fun q => vabs (u q)) (ksub k p))) (box R))) (box R) = J
  generalize lsumK (fun q => vabs (u q)) (box R) = Xs
  generalize lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R) = Ys
  generalize lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs (u q)))) (box R) = Zs
  generalize M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one)) = c
  intro t1 t3 hc
  have h2 : ratPos.nn (M c (A ratR.one ratR.one)) := ratPos.nn_mul _ _ hc (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  exact ShiftSum.nn_eq _ (A (A (M c (A J J)) (N T)) (M (M c (A ratR.one ratR.one)) (A (A (M Ys Ys) (M Xs Zs)) (N J))))
    (by lib_ring) (ratPos.nn_add _ _ t1 (ratPos.nn_mul _ _ h2 t3))

end NonlinY

#print axioms NonlinY.nonlin_y
