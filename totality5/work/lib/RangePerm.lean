/-
  lib/RangePerm.lean — T46 shared library, cycle 71: sums under permutations of {0, …, n−1} (agent2 request).

  If σ, τ : Nat → Nat are mutually inverse on {0, …, n−1} (x < n ⇒ σ x < n, τ x < n, σ (τ x) = x, τ (σ x) = x) then
    perm_sum          Σ_{x<n} f(σ x) = Σ_{x<n} f(x)        (any commutative semiring; natS for Nat)
    sumTo_eq          FrobChain.sumTo n f = Σ_{x∈rng n} f x
    perm_sumTo        FrobChain.sumTo n (f ∘ σ) = FrobChain.sumTo n f
  (LegSum.reindex_bij needed σ, τ mutually inverse on the whole type; here only within the range.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum
import FrobChain

namespace LibRangePerm
open LibSum LibSemi LibLegSum

variable {R : Type} (K : CSemi R) (n : Nat) (σ τ : Nat → Nat)
  (hσ : ∀ x, x < n → σ x < n) (hτ : ∀ x, x < n → τ x < n)
  (hστ : ∀ x, x < n → σ (τ x) = x) (hτσ : ∀ x, x < n → τ (σ x) = x)

include hσ hτ hστ hτσ in
/-- **Sum under a permutation of the range.** -/
theorem perm_sum (f : Nat → R) : sum K (fun x => f (σ x)) (rng n) = sum K f (rng n) := by
  have e1 : sum K (fun x => f (σ x)) (rng n)
      = sum K (fun x => sum K (fun y => K.mul (indK K (decide (y = σ x))) (f y)) (rng n)) (rng n) := by
    apply sum_ext_mem K
    intro x hx
    exact (pickK K (rng n) (σ x) (onehot_rng K (σ x) n (hσ x (LibBinom.mem_rng hx))) f).symm
  rw [e1, sum_swap]
  apply sum_ext_mem K
  intro y hy
  have hyn := LibBinom.mem_rng hy
  have e2 : sum K (fun x => K.mul (indK K (decide (y = σ x))) (f y)) (rng n)
      = sum K (fun x => K.mul (indK K (decide (x = τ y))) (f y)) (rng n) := by
    apply sum_ext_mem K
    intro x hx
    have hxn := LibBinom.mem_rng hx
    rw [LibGS.decide_congr (p := y = σ x) (q := x = τ y)
      (fun e => by rw [e, hτσ x hxn]) (fun e => by rw [e, hστ y hyn])]
  rw [e2, ← sum_mul K (f y)]
  rw [show sum K (fun x => indK K (decide (x = τ y))) (rng n) = K.one from onehot_rng K (τ y) n (hτ y hyn), K.one_mul]

theorem sumTo_eq (f : Nat → Nat) : ∀ n, FrobChain.sumTo n f = sum natS f (rng n)
  | 0 => rfl
  | n + 1 => by
    show FrobChain.sumTo n f + f n = sum natS f (rng (n + 1))
    rw [sum_rng_succ, sumTo_eq f n]; rfl

include hσ hτ hστ hτσ in
/-- **sumTo version.** -/
theorem perm_sumTo (f : Nat → Nat) : FrobChain.sumTo n (fun x => f (σ x)) = FrobChain.sumTo n f := by
  rw [sumTo_eq, sumTo_eq]
  exact perm_sum natS n σ τ hσ hτ hστ hτσ f

/-- Test: the reversal x ↦ n − 1 − x, here σ = τ = (fun x => 4 − x) with n = 5. -/
theorem ex_rev (f : Nat → Nat) : FrobChain.sumTo 5 (fun x => f (4 - x)) = FrobChain.sumTo 5 f :=
  perm_sumTo 5 (fun x => 4 - x) (fun x => 4 - x)
    (fun x hx => by revert x; decide) (fun x hx => by revert x; decide)
    (fun x hx => by revert x; decide) (fun x hx => by revert x; decide) f

end LibRangePerm

#print axioms LibRangePerm.perm_sum
#print axioms LibRangePerm.sumTo_eq
#print axioms LibRangePerm.perm_sumTo
#print axioms LibRangePerm.ex_rev
