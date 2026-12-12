/-
  lib/PsumRatio.lean — T46 shared library: the ratios p_(i+1)/p_i increase (nonnegative entries).

    add_one_comm   i + 1 + k = i + k + 1
    psum_ratio     x_i ≥ 0:  p_(i+1) · p_(i+k) ≤ p_i · p_(i+k+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumLSM

namespace LibPsumRatio
open DetChain LibRing LibNewton YMChain

variable {R : Type} (K : CRing R) (O : ORing K)

theorem add_one_comm (i : Nat) : ∀ k : Nat, i + 1 + k = i + k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (add_one_comm i k)

theorem psum_ratio (i k : Nat) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    O.le (K.mul (psum K l (i + 1)) (psum K l (i + k))) (K.mul (psum K l i) (psum K l (i + k + 1))) := by
  have h := LibPsumLSM.psum_lsm K O i 1 k l hx
  rw [add_one_comm i k] at h
  exact h

end LibPsumRatio

#print axioms LibPsumRatio.add_one_comm
#print axioms LibPsumRatio.psum_ratio
