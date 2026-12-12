/-
  lang/RootDiff — all root differences are units (LGL P2d-0, T4, good shift). For a chain
  Q_i = (x − b_i) Q_(i+1) (i < N) over a commutative ring with Q_0'(b_k) a unit for every k < N,
      b_k − b_i is a unit for all i ≠ k < N                                                      (diff_unit)
  (i < k from the chain at b_k, lang/SepUnit.chainB and lang/SplitUnit.prodK_unit; i > k by symmetry).
    unit_neg, lt_unit, diff_unit
  Lean 4 core plus lang/SepUnit; proofs by hand (lib_ring), no axioms.
-/
import lang.SepUnit

namespace RootDiff

open DetChain
open LibPoly (ev)
open Found.Mot57 (Ext)
open HenselPoly (derivP)
open LinFacM (lin)
open SplitUnit (Unit prodK prodK_unit unit_mul_l)

variable {R : Type} (K : CRing R)

theorem unit_neg (a b : R) (h : Unit K (K.add a (K.neg b))) : Unit K (K.add b (K.neg a)) := by
  cases h with
  | intro w hw => exact ⟨K.neg w, by rw [← hw]; lib_ring⟩

theorem lt_unit (b : Nat → R) (Q : Nat → List R) (N : Nat) (hQ : ∀ i, i < N → Ext K (lin K (b i) (Q (i + 1))) (Q i))
    (hu : ∀ k, k < N → Unit K (ev K (derivP K (Q 0)) (b k))) (i k : Nat) (hk : k < N) (hik : i < k) :
    Unit K (K.add (b k) (K.neg (b i))) := by
  have hc := (SepUnit.chainB K b Q N hQ k hk k 0 (Nat.zero_add k)).2
  have hP : Unit K (prodK K b k 0 k) := by
    have hu' := hu k hk
    rw [hc] at hu'
    exact unit_mul_l K _ _ hu'
  have e := prodK_unit K b k k 0 hP i hik
  rw [Nat.zero_add] at e
  exact e

/-- **b_k − b_i is a unit for i ≠ k.** -/
theorem diff_unit (b : Nat → R) (Q : Nat → List R) (N : Nat)
    (hQ : ∀ i, i < N → Ext K (lin K (b i) (Q (i + 1))) (Q i))
    (hu : ∀ k, k < N → Unit K (ev K (derivP K (Q 0)) (b k))) (i k : Nat) (hi : i < N) (hk : k < N) (hne : i ≠ k) :
    Unit K (K.add (b k) (K.neg (b i))) := by
  cases Nat.lt_or_ge i k with
  | inl h => exact lt_unit K b Q N hQ hu i k hk h
  | inr h => exact unit_neg K _ _ (lt_unit K b Q N hQ hu k i hi (Nat.lt_of_le_of_ne h (fun e => hne e.symm)))

end RootDiff

#print axioms RootDiff.unit_neg
#print axioms RootDiff.lt_unit
#print axioms RootDiff.diff_unit
