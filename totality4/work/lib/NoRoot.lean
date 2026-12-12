/-
  lib/NoRoot.lean — T46 shared library, cycle 142: absence of roots in ℤ/(k+1) by computation.

    noRootB k f         f(mk i) ≠ 0 for all i ≤ k (Bool, LibRangeB.allR)
    no_root             noRootB k f = true ⇒ ∀ x : ZN k, f(x) ≠ 0
    test: x³ − 2 has no root in 𝔽₇ (2 is not a cube mod 7)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RangeB
import lib.EulerCrit

namespace LibNoRoot
open LibMod LibPoly LibRangeB

variable (k : Nat)

instance decZNk : DecidableEq (ZN k) := LibEulerCrit.decZN k

def noRootB (f : List (ZN k)) : Bool := allR (fun i => !decide (ev (znR k) f (mk k i) = (znR k).zero)) (k + 1)

theorem no_root (f : List (ZN k)) (h : noRootB k f = true) (x : ZN k) : ev (znR k) f x ≠ (znR k).zero := by
  intro hx
  have hi := allR_spec _ (k + 1) h x.val x.property
  rw [mk_val k x, hx] at hi
  have : decide ((znR k).zero = (znR k).zero) = true := decide_eq_true rfl
  rw [this] at hi; exact Bool.noConfusion hi

example : noRootB 6 [mk 6 5, mk 6 0, mk 6 0, mk 6 1] = true := by decide

end LibNoRoot

#print axioms LibNoRoot.no_root
