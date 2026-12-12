/-
  lang/Euc7PS — T49 (ℓ = 7, Euclid step 4): **sums over a list do not change under insertion sort** (FTAChain.isort),
  so the pair sum PS = |L|·Σf² − (Σf)² = Σ_(i<j) (f a_i − f a_j)² of any weight f : ℕ → ℤ can be computed on the
  sorted list.
    sumF, sumF_ins, sumF_isort, psF, psF_isort, ps7
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import FTAChain
import lib.IntRing

namespace Euc7PS

open FTAChain

def sumF (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: L => f a + sumF f L

theorem sumF_ins (f : Nat → Int) (p : Nat) : ∀ m : List Nat, sumF f (ins p m) = f p + sumF f m
  | [] => rfl
  | q :: m =>
    match le_or_lt p q with
    | Or.inl ⟨k, h⟩ => congrArg (sumF f) (ins_le p q m k h)
    | Or.inr ⟨k, h⟩ => by
      rw [ins_gt p q m k h]
      show f q + sumF f (ins p m) = f p + (f q + sumF f m)
      rw [sumF_ins f p m]
      lib_int

theorem sumF_isort (f : Nat → Int) : ∀ L : List Nat, sumF f (isort L) = sumF f L
  | [] => rfl
  | p :: m => by
    show sumF f (ins p (isort m)) = f p + sumF f m
    rw [sumF_ins f p (isort m), sumF_isort f m]

/-- Pair sum |L|·Σf² − (Σf)². -/
def psF (f : Nat → Int) (L : List Nat) : Int :=
  sumF (fun _ => 1) L * sumF (fun a => f a * f a) L - sumF f L * sumF f L

theorem psF_isort (f : Nat → Int) (L : List Nat) : psF f (isort L) = psF f L := by
  unfold psF
  rw [sumF_isort, sumF_isort, sumF_isort]

/-- For seven points the pair sum is the sum of squared differences. -/
theorem ps7 (f : Nat → Int) (a0 a1 a2 a3 a4 a5 a6 : Nat) :
    psF f [a0, a1, a2, a3, a4, a5, a6]
      = (f a0 - f a1) * (f a0 - f a1) + (f a0 - f a2) * (f a0 - f a2) + (f a0 - f a3) * (f a0 - f a3)
        + (f a0 - f a4) * (f a0 - f a4) + (f a0 - f a5) * (f a0 - f a5) + (f a0 - f a6) * (f a0 - f a6)
        + (f a1 - f a2) * (f a1 - f a2) + (f a1 - f a3) * (f a1 - f a3) + (f a1 - f a4) * (f a1 - f a4)
        + (f a1 - f a5) * (f a1 - f a5) + (f a1 - f a6) * (f a1 - f a6)
        + (f a2 - f a3) * (f a2 - f a3) + (f a2 - f a4) * (f a2 - f a4) + (f a2 - f a5) * (f a2 - f a5)
        + (f a2 - f a6) * (f a2 - f a6)
        + (f a3 - f a4) * (f a3 - f a4) + (f a3 - f a5) * (f a3 - f a5) + (f a3 - f a6) * (f a3 - f a6)
        + (f a4 - f a5) * (f a4 - f a5) + (f a4 - f a6) * (f a4 - f a6)
        + (f a5 - f a6) * (f a5 - f a6) := by
  show (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) * (f a0 * f a0 + (f a1 * f a1 + (f a2 * f a2 + (f a3 * f a3
      + (f a4 * f a4 + (f a5 * f a5 + (f a6 * f a6 + 0)))))))
    - (f a0 + (f a1 + (f a2 + (f a3 + (f a4 + (f a5 + (f a6 + 0))))))) * (f a0 + (f a1 + (f a2 + (f a3 + (f a4 + (f a5 + (f a6 + 0))))))) = _
  lib_int

end Euc7PS

#print axioms Euc7PS.sumF
#print axioms Euc7PS.sumF_ins
#print axioms Euc7PS.sumF_isort
#print axioms Euc7PS.psF
#print axioms Euc7PS.psF_isort
#print axioms Euc7PS.ps7
