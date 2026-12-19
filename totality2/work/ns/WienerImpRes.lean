/-
  ns/WienerImpRes.lean — T37 goal G795cnB-S4e1 (the implicit step with a residual): if a' is supported in the box
  and solves the implicit step up to a residual r,
      (1 + h nu |k|^2) a'_k = (a_k + r_k) + h N(a')_k      for k in the box,
  with h, nu >= 0 and 48 X' <= nu, then X' <= X + R, where R = sum_box |r_k|. This is the form used with the rational
  Picard iterates of the implicit step (whose residual is small), so no exact solution is needed.
    res_step     the statement
  Lean 4 core plus ns/WienerImpStep, ns/LsumPerm. Proofs by hand.
-/
import ns.WienerImpStep
import ns.LsumPerm

namespace WienerImpRes
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The Wiener norm grows at most by the residual in one small-data implicit step.** -/
theorem res_step (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a r a' : K3 → V)
    (hs' : ∀ q, inBox R q = false → vabs (a' q) = ratR.zero)
    (hrel : ∀ k, k ∈ box R →
      vsc (A ratR.one (M (M h nu) (k2 k))) (a' k) = vadd (vadd (a k) (r k)) (vsc h (nonlin R a' k)))
    (hsmall : ratPos.nn (A nu (N (M c48 (lsumK (fun q => vabs (a' q)) (box R)))))) :
    ratPos.nn (A (A (lsumK (fun q => vabs (a q)) (box R)) (lsumK (fun q => vabs (r q)) (box R)))
      (N (lsumK (fun q => vabs (a' q)) (box R)))) := by
  have t1 := WienerImpStep.imp_step R h nu hh hnu (fun k => vadd (a k) (r k)) a' hs' hrel hsmall
  have t2 := ShiftSum.lsum_le (fun q => A (vabs (a q)) (vabs (r q))) (fun q => vabs (vadd (a q) (r q)))
    (fun q => vabs_add (a q) (r q)) (box R)
  rw [LsumPerm.lsum_add (fun q => vabs (a q)) (fun q => vabs (r q)) (box R)] at t2
  exact ShiftSum.nn_eq _ (A (A (A (lsumK (fun q => vabs (a q)) (box R)) (lsumK (fun q => vabs (r q)) (box R)))
      (N (lsumK (fun q => vabs (vadd (a q) (r q))) (box R))))
      (A (lsumK (fun q => vabs (vadd (a q) (r q))) (box R)) (N (lsumK (fun q => vabs (a' q)) (box R)))))
    (by
      generalize lsumK (fun q => vabs (a q)) (box R) = X
      generalize lsumK (fun q => vabs (r q)) (box R) = Rr
      generalize lsumK (fun q => vabs (vadd (a q) (r q))) (box R) = Y
      generalize lsumK (fun q => vabs (a' q)) (box R) = X'
      lib_ring)
    (ratPos.nn_add _ _ t2 t1)

end WienerImpRes

#print axioms WienerImpRes.res_step
