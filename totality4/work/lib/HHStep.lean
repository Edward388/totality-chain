/-
  lib/HHStep.lean — T46 shared library: removal-sum bounds for complete homogeneous sums.

    hh_step      0 ≤ x_i ≤ M:      e_1 h_k − p_2 h_(k−1) ≤ M · (n h_k − e_1 h_(k−1))
    hh_step_ge   0 ≤ m ≤ x_i:      m · (n h_k − e_1 h_(k−1)) ≤ e_1 h_k − p_2 h_(k−1)
  (h_(k−1) written sh (hh l) k as in DerivHH / EulerHH.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerHH
import lib.EsymStep
import lib.HHIneq

namespace LibHHStep
open DetChain LibRing LibNewton YMChain LibEulerEsym LibDerivEsym LibHDual LibHHBridge LibEsymRev LibDerivHH LibEulerHH

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hh_step (M : R) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) (k : Nat) :
    O.le (K.add (K.mul (esym K l 1) (hh K l k)) (K.neg (K.mul (psum K l 2) (sh K (hh K l) k))))
      (K.mul M (K.add (K.mul (castN K l.length) (hh K l k)) (K.neg (K.mul (esym K l 1) (sh K (hh K l) k))))) := by
  have h := LibEsymStep.Rw_le_R1 K O M l (fun o => hh K o k) hx (fun o ho => LibHHIneq.hh_nn K O o ho k)
  rw [euler_hh K l k, deriv_hh K l k] at h
  exact h

theorem hh_step_ge (m : R) (hm : O.le K.zero m) (l : List R) (hx : ∀ x, List.Mem x l → O.le m x) (k : Nat) :
    O.le (K.mul m (K.add (K.mul (castN K l.length) (hh K l k)) (K.neg (K.mul (esym K l 1) (sh K (hh K l) k)))))
      (K.add (K.mul (esym K l 1) (hh K l k)) (K.neg (K.mul (psum K l 2) (sh K (hh K l) k)))) := by
  have h := LibEsymStep.Rw_ge_R1 K O m hm l (fun o => hh K o k) hx (fun o ho => LibHHIneq.hh_nn K O o ho k)
  rw [euler_hh K l k, deriv_hh K l k] at h
  exact h

end LibHHStep

#print axioms LibHHStep.hh_step
#print axioms LibHHStep.hh_step_ge
