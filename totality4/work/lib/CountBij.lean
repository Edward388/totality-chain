/-
  lib/CountBij.lean — T46 shared library (G1515e1, counting for Jacobi's two-square formula): counting under bijections.

    S1_zero_fn    Σ_{a<A} 0 = 0
    S1_swap       Σ_{i<N} Σ_{j<M} f i j = Σ_{j<M} Σ_{i<N} f i j
    S1_ind_eq     Σ_{j<M} [j = t] = [t < M]-style: = 1 if t < M, 0 if M ≤ t (Bool beq form)
    count_bij     P on [0,N), Q on [0,M); σ : P → Q, τ : Q → P mutually inverse  ⇒  #{i < N : P i} = #{j < M : Q j}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqP1

namespace LibCountBij
open LibSumScale

theorem S1_zero_fn : ∀ A, S1 (fun _ => 0) A = 0
  | 0 => rfl
  | A + 1 => by show S1 (fun _ => 0) A + 0 = 0; rw [S1_zero_fn A]

theorem S1_add2 (g h : Nat → Nat) : ∀ B, S1 (fun a => g a + h a) B = S1 g B + S1 h B :=
  LibTwoSqP1.S1_add g h

theorem S1_swap (f : Nat → Nat → Nat) (M : Nat) : ∀ N,
    S1 (fun i => S1 (fun j => f i j) M) N = S1 (fun j => S1 (fun i => f i j) N) M
  | 0 => (S1_zero_fn M).symm
  | N + 1 => by
    show S1 (fun i => S1 (fun j => f i j) M) N + S1 (fun j => f N j) M
      = S1 (fun j => S1 (fun i => f i j) N + f N j) M
    rw [S1_swap f M N, S1_add2]

/-- Σ_{j<M} [j = t] = 1 for t < M (Bool form) -/
theorem S1_hit (M t : Nat) (h : t < M) : S1 (fun j => cond (Nat.beq j t) 1 0) M = 1 :=
  LibTwoSqP1.S1_ind_lt t M h

theorem count_bij (N M : Nat) (P Q : Nat → Bool) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < N → P i = true → σ i < M ∧ Q (σ i) = true)
    (hτ : ∀ j, j < M → Q j = true → τ j < N ∧ P (τ j) = true)
    (hστ : ∀ j, j < M → Q j = true → σ (τ j) = j) (hτσ : ∀ i, i < N → P i = true → τ (σ i) = i) :
    S1 (fun i => cond (P i) 1 0) N = S1 (fun j => cond (Q j) 1 0) M := by
  -- both equal Σ_i Σ_j [P i ∧ j = σ i]
  have e1 : S1 (fun i => cond (P i) 1 0) N
      = S1 (fun i => S1 (fun j => cond (P i && Nat.beq j (σ i)) 1 0) M) N :=
    S1_ext _ _ N (fun i hi => by
      cases hp : P i
      · show 0 = S1 (fun j => cond (false && Nat.beq j (σ i)) 1 0) M
        exact (S1_ext _ (fun _ => 0) M (fun _ _ => rfl)).trans (S1_zero_fn M) |>.symm
      · show 1 = S1 (fun j => cond (true && Nat.beq j (σ i)) 1 0) M
        exact (S1_hit M (σ i) (hσ i hi hp).1).symm)
  have e2 : S1 (fun j => cond (Q j) 1 0) M
      = S1 (fun j => S1 (fun i => cond (Q j && Nat.beq i (τ j)) 1 0) N) M :=
    S1_ext _ _ M (fun j hj => by
      cases hq : Q j
      · show 0 = S1 (fun i => cond (false && Nat.beq i (τ j)) 1 0) N
        exact (S1_ext _ (fun _ => 0) N (fun _ _ => rfl)).trans (S1_zero_fn N) |>.symm
      · show 1 = S1 (fun i => cond (true && Nat.beq i (τ j)) 1 0) N
        exact (S1_hit N (τ j) (hτ j hj hq).1).symm)
  rw [e1, e2, S1_swap]
  refine S1_ext _ _ M (fun j hj => S1_ext _ _ N (fun i hi => ?_))
  show cond (P i && Nat.beq j (σ i)) 1 0 = cond (Q j && Nat.beq i (τ j)) 1 0
  cases hp : P i <;> cases hq : Q j
  · rfl
  · -- P i false, Q j true: i = τ j would make P i true
    cases e : Nat.beq i (τ j)
    · rfl
    · rw [Nat.eq_of_beq_eq_true e, (hτ j hj hq).2] at hp; exact Bool.noConfusion hp
  · cases e : Nat.beq j (σ i)
    · rfl
    · rw [Nat.eq_of_beq_eq_true e, (hσ i hi hp).2] at hq; exact Bool.noConfusion hq
  · cases e : Nat.beq j (σ i) <;> cases e' : Nat.beq i (τ j)
    · rfl
    · exfalso
      have := hστ j hj hq
      rw [← Nat.eq_of_beq_eq_true e'] at this
      rw [this, LibMod.beq_self] at e; exact Bool.noConfusion e
    · exfalso
      have := hτσ i hi hp
      rw [← Nat.eq_of_beq_eq_true e] at this
      rw [this, LibMod.beq_self] at e'; exact Bool.noConfusion e'
    · rfl

theorem S1_append' (g : Nat → Nat) (A : Nat) : ∀ B, S1 g (A + B) = S1 g A + S1 (fun j => g (A + j)) B
  | 0 => rfl
  | B + 1 => by
    show S1 g (A + B) + g (A + B) = S1 g A + (S1 (fun j => g (A + j)) B + g (A + B))
    rw [S1_append' g A B]; lib_nat

/-- double sum over [0,N) × [0,L) = single sum over i < N·L with (i / L, i % L), 0 < L -/
theorem S1_pair (L : Nat) (hL : 0 < L) (f : Nat → Nat → Nat) : ∀ N,
    S1 (fun a => S1 (fun b => f a b) L) N = S1 (fun i => f (LibMod.dv L i) (LibMod.md L i)) (L * N)
  | 0 => by rw [Nat.mul_zero]; rfl
  | N + 1 => by
    show S1 (fun a => S1 (fun b => f a b) L) N + S1 (fun b => f N b) L = _
    rw [show L * (N + 1) = L * N + L by lib_nat, S1_append', S1_pair L hL f N]
    congr 1
    exact S1_ext _ _ L (fun b hb => by
      have h := LibMod.md_unique (n := L) (a := L * N + b) (q := N) (r := b) hb rfl
      show f N b = f (LibMod.dv L (L * N + b)) (LibMod.md L (L * N + b))
      rw [h.1, h.2])

end LibCountBij

#print axioms LibCountBij.S1_zero_fn
#print axioms LibCountBij.S1_swap
#print axioms LibCountBij.S1_hit
#print axioms LibCountBij.count_bij
#print axioms LibCountBij.S1_pair

#print axioms LibCountBij.S1_add2
#print axioms LibCountBij.S1_append'
