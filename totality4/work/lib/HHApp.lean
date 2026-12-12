/-
  lib/HHApp.lean — T46 shared library: complete homogeneous sums of a concatenation.

    hh_app    h_k(l₁ ++ l₂) = Σ_{i ≤ k} h_i(l₁) h_{k−i}(l₂)     (= LibNewton.cv)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHBridge

namespace LibHHApp
open DetChain LibRing LibNewton LibHDual LibHHBridge LibCvAlg LibHNewton

variable {R : Type} (K : CRing R)

/-- **h_k(l₁ ++ l₂) = Σ_{i ≤ k} h_i(l₁) h_{k−i}(l₂).** -/
theorem hh_app (l2 : List R) : ∀ (l1 : List R) (k : Nat), hh K (l1 ++ l2) k = cv K (hh K l1) (hh K l2) k
  | [], k => (cv_delta_l K (hh K l2) k).symm
  | c :: l1, k => by
    show hh K (c :: (l1 ++ l2)) k = cv K (hh K (c :: l1)) (hh K l2) k
    rw [hh_cv, cv_ext K k (pw K c) (pw K c) _ (cv K (hh K l1) (hh K l2)) (fun _ => rfl) (hh_app l2 l1),
      ← cv_assoc, cv_ext K k (fun i => cv K (pw K c) (hh K l1) i) (hh K (c :: l1)) (hh K l2) (hh K l2)
        (fun i => (hh_cv K c l1 i).symm) (fun _ => rfl)]

end LibHHApp

#print axioms LibHHApp.hh_app
