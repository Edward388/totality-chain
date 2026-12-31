/-
  ns/MidRunMidY.lean — T37 goal G795cnR3-S3d-15 (small midpoints along the Y-bounded run): if a sequence a_t of
  states has
      ZY(a_t) <= Z0 + t h^2   for t <= T       (ZY = Y + h (nu/2) T_s, ns/MidOneY.ZY)
  and B >= Z0 + T h^2, then every midpoint m_t = (a_t + a_{t+1})/2 with t < T has enstrophy at most B^2
  (mid_small): Y(a_t) <= ZY(a_t) <= B, so (Y(a_t) + Y(a_{t+1}))/2 <= B, and ns/MidY.ens_mid. With
  ns/MidRunYJ.run_all_y this gives, for small data, one inner depth J whose midpoint run has CN steps with
  tolerance h^4 and small midpoints up to T (run_mid_small): the run part of the existence cell
  MidRunR3T.MidSmallRunT on [0, T].
    y_le       Y(u) <= ZY(u)
    y_bound    Y(a_t) <= B for t <= T
    mid_small  E(m_t) <= B^2 for t < T
  Lean 4 core plus ns/MidRunYJ, ns/MidY. Proofs by hand.
-/
import ns.MidRunYJ
import ns.MidY

namespace MidRunMidY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter MidRun QBle MidRunY

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Y(u) <= ZY(u).** -/
theorem y_le (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u : K3 → V) :
    ratPos.nn (A (MidOneY.ZY R h nu u) (N (MidY.Yv R u))) :=
  ShiftSum.nn_eq _ (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R u)) (by
      show A (A (MidY.Yv R u) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R u))) (N (MidY.Yv R u))
        = M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R u)
      generalize MidY.Yv R u = y
      generalize M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R u) = w
      lib_ring)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)) (MidKeepY.wT_nn R u))

/-- **Y(a_t) <= B for t <= T.** -/
theorem y_bound (R : Nat) (h nu Z0 B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (T : Nat) (a : Nat → K3 → V)
    (hY : ∀ t, t ≤ T → ratPos.nn (A (A Z0 (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (a t)))))
    (hB : ratPos.nn (A B (N (A Z0 (M (castN ratR T) (M h h)))))) (t : Nat) (ht : t ≤ T) :
    ratPos.nn (A B (N (MidY.Yv R (a t)))) := by
  have ⟨j, hj⟩ := NegKernel.le_ex ht
  have c := PicardRun.cmul_le (M h h) (ratPos.nn_mul _ _ hh hh) t j
  rw [hj] at hB
  have z := hY t ht
  have y := y_le R h nu hh hnu (a t)
  exact ShiftSum.nn_eq _ (A (A (A B (N (A Z0 (M (castN ratR (t + j)) (M h h)))))
      (A (M (castN ratR (t + j)) (M h h)) (N (M (castN ratR t) (M h h)))))
      (A (A (A Z0 (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (a t))))
        (A (MidOneY.ZY R h nu (a t)) (N (MidY.Yv R (a t)))))) (by
      generalize MidOneY.ZY R h nu (a t) = zy
      generalize MidY.Yv R (a t) = yy
      generalize M (castN ratR (t + j)) (M h h) = cT
      generalize M (castN ratR t) (M h h) = ct
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hB c) (ratPos.nn_add _ _ z y))

/-- **Small midpoints: E((a_t + a_{t+1})/2) <= B^2 for t < T.** -/
theorem mid_small (R : Nat) (h nu Z0 B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (T : Nat) (a : Nat → K3 → V)
    (hY : ∀ t, t ≤ T → ratPos.nn (A (A Z0 (M (castN ratR t) (M h h))) (N (MidOneY.ZY R h nu (a t)))))
    (hB : ratPos.nn (A B (N (A Z0 (M (castN ratR T) (M h h)))))) (t : Nat) (ht : t < T) :
    ratPos.nn (A (M B B) (N (enstrophy R (GalerkinCN.mid (a t) (a (t + 1)))))) := by
  have y0 := y_bound R h nu Z0 B hh hnu T a hY hB t (Nat.le_of_lt ht)
  have y1 := y_bound R h nu Z0 B hh hnu T a hY hB (t + 1) ht
  have h2 : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl
  have l0 : ratPos.nn (M B (A ratR.one (N (A GalerkinCN.halfQ GalerkinCN.halfQ)))) := by
    rw [h2]
    exact ShiftSum.nn_eq _ ratR.zero (by generalize B = b; lib_ring) ratPos.nn_zero
  have hm : ratPos.nn (A B (N (M GalerkinCN.halfQ (A (MidY.Yv R (a t)) (MidY.Yv R (a (t + 1))))))) :=
    ShiftSum.nn_eq _ (A (M GalerkinCN.halfQ (A B (N (MidY.Yv R (a t)))))
        (A (M GalerkinCN.halfQ (A B (N (MidY.Yv R (a (t + 1))))))
          (M B (A ratR.one (N (A GalerkinCN.halfQ GalerkinCN.halfQ)))))) (by
        generalize MidY.Yv R (a t) = ya
        generalize MidY.Yv R (a (t + 1)) = yb
        generalize GalerkinCN.halfQ = f
        lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn y0) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hf_nn y1) l0))
  exact MidY.ens_mid R (a t) (a (t + 1)) B hm

end MidRunMidY

#print axioms MidRunMidY.y_le
#print axioms MidRunMidY.y_bound
#print axioms MidRunMidY.mid_small
