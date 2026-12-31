/-
  lib/LsumBridge.lean — T46 shared library, cycle 211: LibGaussPhi.lsum = YMChain.lsum (same recursion).

    lsum_eq          LibGaussPhi.lsum f l = YMChain.lsum f l
    gauss_phi_ym     n > 0 ⇒ YMChain.lsum φ (divs n) = n
  Lean 4 core only, no axioms.
-/
import lib.GaussPhi2
import YMChain

namespace LibLsumB
open LibGaussPhi LibGaussPhi2 LibDivs LibPhi

theorem lsum_eq (f : Nat → Nat) : ∀ l : List Nat, lsum f l = YMChain.lsum f l
  | [] => rfl
  | a :: l => by show f a + lsum f l = f a + YMChain.lsum f l; rw [lsum_eq f l]

theorem gauss_phi_ym {n : Nat} (hn : 0 < n) : YMChain.lsum phi (divs n) = n := by
  rw [← lsum_eq]; exact gauss_phi' hn

end LibLsumB

#print axioms LibLsumB.gauss_phi_ym

#print axioms LibLsumB.lsum_eq
