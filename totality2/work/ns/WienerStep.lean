/-
  ns/WienerStep.lean — T37 goal G795cnB-S4a (one step of the Wiener-norm inequality, abstract form): for nonnegative
  mode quantities with
      (1 + h nu w_k) x'_k <= x_k + h n_k                     for every mode k,
      sum n <= C X' D',   X' = sum x',   D' = sum w x' >= 0,   C X' <= nu,   h >= 0,
  the l^1 norm does not grow: X' <= X. Summing the first line gives X' + h nu D' <= X + h sum n <= X + h C X' D',
  and h C X' D' <= h nu D'. With x = |a|, n = |N(a')|, w = |k|^2 this is the small-data step of the implicit scheme
  (ns/NonlinBd, ns/NonlinSum bound sum n by 8 |x'|_1 |x'|_{1,1} and |k|_1 <= 3 |k|^2 on nonzero integer modes).
    lsum_lin     the sum of the step inequalities
    step_le      the statement
  Lean 4 core plus ns/ShiftSum. Proofs by hand.
-/
import ns.ShiftSum

namespace WienerStep
open LibRat LibRing GalerkinQ FlatV ShiftSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Summing the step inequalities.** -/
theorem lsum_lin (x x' w n : K3 → Q) (h c : Q) : ∀ l : List K3,
    lsumK (fun k => A (A (x k) (M h (n k))) (N (M (A ratR.one (M c (w k))) (x' k)))) l
      = A (A (lsumK x l) (M h (lsumK n l))) (N (A (lsumK x' l) (M c (lsumK (fun k => M (w k) (x' k)) l))))
  | [] => by
    show ratR.zero = A (A ratR.zero (M h ratR.zero)) (N (A ratR.zero (M c ratR.zero)))
    lib_ring
  | k :: ks => by
    show A (A (A (x k) (M h (n k))) (N (M (A ratR.one (M c (w k))) (x' k))))
        (lsumK (fun k => A (A (x k) (M h (n k))) (N (M (A ratR.one (M c (w k))) (x' k)))) ks)
      = A (A (A (x k) (lsumK x ks)) (M h (A (n k) (lsumK n ks))))
          (N (A (A (x' k) (lsumK x' ks)) (M c (A (M (w k) (x' k)) (lsumK (fun k => M (w k) (x' k)) ks)))))
    rw [lsum_lin x x' w n h c ks]
    generalize x k = a
    generalize n k = b
    generalize w k = d
    generalize x' k = e
    generalize lsumK x ks = S1
    generalize lsumK n ks = S2
    generalize lsumK x' ks = S3
    generalize lsumK (fun k => M (w k) (x' k)) ks = S4
    lib_ring

/-- **The Wiener norm does not grow in one small-data step.** -/
theorem step_le (l : List K3) (x x' w n : K3 → Q) (h nu C : Q) (hh : ratPos.nn h)
    (hstep : ∀ k, ratPos.nn (A (A (x k) (M h (n k))) (N (M (A ratR.one (M (M h nu) (w k))) (x' k)))))
    (hN : ratPos.nn (A (M C (M (lsumK x' l) (lsumK (fun k => M (w k) (x' k)) l))) (N (lsumK n l))))
    (hD : ratPos.nn (lsumK (fun k => M (w k) (x' k)) l))
    (hsmall : ratPos.nn (A nu (N (M C (lsumK x' l))))) :
    ratPos.nn (A (lsumK x l) (N (lsumK x' l))) := by
  have hs := lsum_nn _ hstep l
  rw [lsum_lin x x' w n h (M h nu) l] at hs
  exact nn_eq _ (A (A (A (A (lsumK x l) (M h (lsumK n l)))
      (N (A (lsumK x' l) (M (M h nu) (lsumK (fun k => M (w k) (x' k)) l)))))
      (M h (A (M C (M (lsumK x' l) (lsumK (fun k => M (w k) (x' k)) l))) (N (lsumK n l)))))
      (M h (M (lsumK (fun k => M (w k) (x' k)) l) (A nu (N (M C (lsumK x' l)))))))
    (by
      generalize lsumK x l = X
      generalize lsumK x' l = X'
      generalize lsumK n l = S
      generalize lsumK (fun k => M (w k) (x' k)) l = D
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hs (ratPos.nn_mul _ _ hh hN))
      (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hD hsmall)))

end WienerStep

#print axioms WienerStep.lsum_lin
#print axioms WienerStep.step_le
