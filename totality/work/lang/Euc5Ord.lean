/-
  lang/Euc5Ord — T49 (general α at ℓ = 5, step 7): **integer order from explicit natural witnesses**, without the core
  order lemmas (which carry propext): a < b from b = a + 1 + k, a ≤ b from b = a + k, and squares are natural.
    lt_of_wit, le_of_wit, sq_nat
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Euc5Ord

theorem lt_of_wit (a b : Int) (k : Nat) (h : b = a + 1 + Int.ofNat k) : a < b := by
  show Int.NonNeg (b - (a + 1))
  rw [h, show a + 1 + Int.ofNat k - (a + 1) = Int.ofNat k by lib_int]
  exact Int.NonNeg.mk k

theorem le_of_wit (a b : Int) (k : Nat) (h : b = a + Int.ofNat k) : a ≤ b := by
  show Int.NonNeg (b - a)
  rw [h, show a + Int.ofNat k - a = Int.ofNat k by lib_int]
  exact Int.NonNeg.mk k

theorem sq_nat (R : Int) : ∃ m : Nat, R * R = Int.ofNat (m * m) :=
  match R with
  | Int.ofNat m => ⟨m, rfl⟩
  | Int.negSucc m => ⟨m + 1, rfl⟩

end Euc5Ord

#print axioms Euc5Ord.lt_of_wit
#print axioms Euc5Ord.le_of_wit
#print axioms Euc5Ord.sq_nat
