/-
  ns/WienerImpStep.lean — T37 goal G795cnB-S4d (the small-data step of the implicit Galerkin scheme in the Wiener
  norm): if the new state a' is supported in the box and solves the implicit step
      (1 + h nu |k|^2) a'_k = a_k + h N(a')_k      for k in the box   (N = GalerkinQ.nonlin R)
  with h, nu >= 0 and 48 X' <= nu, where X = sum_box |a_k|, X' = sum_box |a'_k| (exact l^1 sizes of ns/VAbs), then
  X' <= X. From ns/WienerImp (rel_step, nonlin_sum) and the summation of ns/WienerStep.
    lsum_nn_mem      nonnegative terms on the members
    imp_step         the statement
  Lean 4 core plus ns/WienerImp, ns/WienerStep, ns/GridCoer. Proofs by hand.
-/
import ns.WienerImp
import ns.WienerStep
import ns.GridCoer

namespace WienerImpStep
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lsum_nn_mem (f : K3 → Q) : ∀ l : List K3, (∀ q, q ∈ l → ratPos.nn (f q)) → ratPos.nn (lsumK f l)
  | [], _ => ratPos.nn_zero
  | q :: qs, h => ratPos.nn_add _ _ (h q (List.Mem.head _)) (lsum_nn_mem f qs (fun r hr => h r (List.Mem.tail _ hr)))

/-- **The Wiener norm does not grow in one small-data implicit step.** -/
theorem imp_step (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a a' : K3 → V)
    (hs' : ∀ q, inBox R q = false → vabs (a' q) = ratR.zero)
    (hrel : ∀ k, k ∈ box R →
      vsc (A ratR.one (M (M h nu) (k2 k))) (a' k) = vadd (a k) (vsc h (nonlin R a' k)))
    (hsmall : ratPos.nn (A nu (N (M c48 (lsumK (fun q => vabs (a' q)) (box R)))))) :
    ratPos.nn (A (lsumK (fun q => vabs (a q)) (box R)) (N (lsumK (fun q => vabs (a' q)) (box R)))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (vabs (a k)) (M h (vabs (nonlin R a' k))))
      (N (M (A ratR.one (M (M h nu) (k2 k))) (vabs (a' k))))) := fun k hk =>
    rel_step _ h (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (GridCoer.k2_nn k)))
      hh (a' k) (a k) (nonlin R a' k) (hrel k hk)
  have hs := lsum_nn_mem _ (box R) hstep
  rw [WienerStep.lsum_lin (fun q => vabs (a q)) (fun q => vabs (a' q)) k2 (fun k => vabs (nonlin R a' k)) h
    (M h nu) (box R)] at hs
  have hN := nonlin_sum R a' hs'
  have hD : ratPos.nn (lsumK (fun q => M (k2 q) (vabs (a' q))) (box R)) :=
    lsum_nn _ (fun q => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)) (box R)
  exact ShiftSum.nn_eq _ (A (A (A (A (lsumK (fun q => vabs (a q)) (box R)) (M h (lsumK (fun k => vabs (nonlin R a' k)) (box R))))
      (N (A (lsumK (fun q => vabs (a' q)) (box R)) (M (M h nu) (lsumK (fun k => M (k2 k) (vabs (a' k))) (box R))))))
      (M h (A (M c48 (M (lsumK (fun q => vabs (a' q)) (box R)) (lsumK (fun q => M (k2 q) (vabs (a' q))) (box R))))
        (N (lsumK (fun k => vabs (nonlin R a' k)) (box R))))))
      (M h (M (lsumK (fun q => M (k2 q) (vabs (a' q))) (box R)) (A nu (N (M c48 (lsumK (fun q => vabs (a' q)) (box R))))))))
    (by
      generalize lsumK (fun q => vabs (a q)) (box R) = X
      generalize lsumK (fun q => vabs (a' q)) (box R) = X'
      generalize lsumK (fun k => vabs (nonlin R a' k)) (box R) = S
      generalize lsumK (fun q => M (k2 q) (vabs (a' q))) (box R) = D
      generalize c48 = C
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hs (ratPos.nn_mul _ _ hh hN))
      (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hD hsmall)))

end WienerImpStep

#print axioms WienerImpStep.lsum_nn_mem
#print axioms WienerImpStep.imp_step
