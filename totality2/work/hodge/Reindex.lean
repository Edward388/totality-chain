/-
  hodge/Reindex.lean — T41 cycle 102: reindexing a finite Nat sum by a bijection given with its inverse
  (piece 1 of the general proof that standard characters are Hodge).

  Lean 4 core plus ESChain (eqI, sum_eqI, b2n), FrobChain (sumTo, sum_ext), bsd/CubeCount (sum_swap).
    reindex   σ, τ : [0, n) → [0, n), τ(σ k) = k, σ(τ j) = j  ⇒  Σ_{k<n} f(σ k) = Σ_{j<n} f j
  Proof: f(σ k) = Σ_j [σ k = j] f j, exchange the sums, and Σ_k [σ k = j] = 1 (the unique k is τ j).
-/
import bsd.CubeCount

namespace Reindex
open FTAChain FrobChain QRChain ESChain CubeCount

theorem pick (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) :
    sumTo n (fun j => eqI i j * f j) = f i := by
  have e : ∀ j, eqI i j * f j = eqI j i * f i := by
    intro j
    unfold eqI
    match Nat.decEq i j with
    | isTrue h => rw [ite_eq_left h, ite_eq_left h.symm, h]
    | isFalse h => rw [ite_eq_right h, ite_eq_right (fun e => h e.symm), Nat.zero_mul, Nat.zero_mul]
  rw [sum_ext _ _ _ (fun j _ => e j), ← sum_mul, sum_eqI i n hi, Nat.one_mul]

theorem reindex (n : Nat) (f σ τ : Nat → Nat) (hσ : ∀ k, k < n → σ k < n) (hτ : ∀ j, j < n → τ j < n)
    (h1 : ∀ k, k < n → τ (σ k) = k) (h2 : ∀ j, j < n → σ (τ j) = j) :
    sumTo n (fun k => f (σ k)) = sumTo n f := by
  have e1 : sumTo n (fun k => f (σ k)) = sumTo n (fun k => sumTo n (fun j => eqI (σ k) j * f j)) :=
    sum_ext _ _ _ (fun k hk => (pick n f (σ k) (hσ k hk)).symm)
  rw [e1, sum_swap]
  apply sum_ext; intro j hj
  -- Σ_k [σ k = j] f j = f j
  have e2 : ∀ k, k < n → eqI (σ k) j * f j = eqI k (τ j) * f j := by
    intro k hk
    unfold eqI
    match Nat.decEq (σ k) j with
    | isTrue h =>
      have : k = τ j := by rw [← h1 k hk, h]
      rw [ite_eq_left h, ite_eq_left this]
    | isFalse h =>
      have : ¬ k = τ j := fun e => h (by rw [e, h2 j hj])
      rw [ite_eq_right h, ite_eq_right this]
  rw [sum_ext _ _ _ e2, ← sum_mul, sum_eqI (τ j) n (hτ j hj), Nat.one_mul]

end Reindex

#print axioms Reindex.pick
#print axioms Reindex.reindex
