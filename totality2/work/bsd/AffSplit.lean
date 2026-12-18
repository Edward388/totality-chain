/-
  bsd/AffSplit.lean — BSD goal T39F-E1c-4 -3 and -4 (the case split of the affine, affine branch): for elements of
  K = Q[t]/(g) the alternatives used by the branches of MapsTo are decided constructively by looking at the
  canonical representative of a difference (a list: empty or not), with no decidable equality on Q needed:
    zero_cases   a = 0, or a is not 0
    x_cases      x1 = x2, or x1 differs from x2
    eq_of_sub    x2 - x1 = 0 gives x2 = x1
  Lean 4 core plus bsd/KCRing, lib/RingTac. Proofs by hand.
-/
import bsd.KEval

namespace AffSplit
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **a = 0 or a is not 0.** -/
theorem zero_cases (a : Kt g) : a = CRing.zero KR ∨ a.1 ≠ [] := by
  cases h : a.1 with
  | nil => exact Or.inl (Subtype.ext h)
  | cons x l => exact Or.inr (fun e => nomatch e)

theorem eq_of_sub (x1 x2 : Kt g) (h : CRing.add KR x2 (CRing.neg KR x1) = CRing.zero KR) : x2 = x1 :=
  calc x2 = CRing.add KR (CRing.add KR x2 (CRing.neg KR x1)) x1 := by lib_ring
    _ = CRing.add KR (CRing.zero KR) x1 := by rw [h]
    _ = x1 := by lib_ring

include n hg hg1 in
/-- **x1 = x2 or x1 differs from x2.** -/
theorem x_cases (x1 x2 : Kt g) : x1 = x2 ∨ x1.1 ≠ x2.1 := by
  cases zero_cases g n hg hg1 (CRing.add KR x2 (CRing.neg KR x1)) with
  | inl h => exact Or.inl (eq_of_sub g n hg hg1 x1 x2 h).symm
  | inr h =>
    refine Or.inr (fun e => h ?_)
    have e' : x1 = x2 := Subtype.ext e
    rw [e']
    have z : CRing.add KR x2 (CRing.neg KR x2) = CRing.zero KR := by lib_ring
    rw [z]
    rfl

end

end AffSplit

#print axioms AffSplit.zero_cases
#print axioms AffSplit.eq_of_sub
#print axioms AffSplit.x_cases
