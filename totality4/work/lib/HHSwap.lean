/-
  lib/HHSwap.lean — T46 shared library: complete homogeneous sums do not depend on the order of the first two entries.

    hh_swap    h_k(a :: b :: l) = h_k(b :: a :: l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHBridge

namespace LibHHSwap
open DetChain LibRing LibNewton LibHDual LibHHBridge LibCvAlg

variable {R : Type} (K : CRing R)

theorem hh_swap (a b : R) (l : List R) (k : Nat) : hh K (a :: b :: l) k = hh K (b :: a :: l) k := by
  rw [hh_cv, cv_ext K k (pw K a) (pw K a) _ (cv K (pw K b) (hh K l)) (fun _ => rfl) (hh_cv K b l),
    hh_cv, cv_ext K k (pw K b) (pw K b) _ (cv K (pw K a) (hh K l)) (fun _ => rfl) (hh_cv K a l),
    ← cv_assoc, ← cv_assoc]
  exact cv_ext K k _ _ _ _ (fun i => cv_comm K i _ _) (fun _ => rfl)

end LibHHSwap

#print axioms LibHHSwap.hh_swap
