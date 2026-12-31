/-
  lib/DworkStep.lean — T46 shared library: the inductive step of Dwork's lemma, giving integrality of Witt
  polynomials (agent1 LGL P2d). Let σ be a ring endomorphism of R lifting Frobenius modulo q = p·1
  (σ a ≡ a^p mod q for all a), p = k + 2 prime. If S_0, …, S_n are given and Φ ≡ σ(w_n(S)) mod q^(n+1), then
  Φ − w_n(S^p) ∈ q^(n+1) R, i.e. Φ = w_(n+1)(S_0, …, S_n, s) for some s ∈ R: the next Witt coordinate exists in R.
  (For Witt addition over Z[x, y] take σ x_i = x_i^p and Φ = w_(n+1)(x) + w_(n+1)(y).)
    Endo, endo_castN, endo_pw, endo_sum_rng, endo_ghost     σ commutes with ghost components
    dwork_step                                               the next coordinate exists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GhostInt

namespace LibDworkStep
open DetChain LibRing LibSum LibBinom LibZp LibFrobLift LibGhostInt

variable {R : Type} (K : CRing R)

/-- a ring endomorphism. -/
structure Endo where
  f : R → R
  add : ∀ a b, f (K.add a b) = K.add (f a) (f b)
  mul : ∀ a b, f (K.mul a b) = K.mul (f a) (f b)
  one : f K.one = K.one
  zero : f K.zero = K.zero

variable (σ : Endo K)

theorem endo_castN : ∀ m, σ.f (castN K m) = castN K m
  | 0 => σ.zero
  | m + 1 => by
    show σ.f (K.add K.one (castN K m)) = K.add K.one (castN K m)
    rw [σ.add, σ.one, endo_castN m]

theorem endo_pw (a : R) : ∀ n, σ.f (pw K a n) = pw K (σ.f a) n
  | 0 => σ.one
  | n + 1 => by
    show σ.f (K.mul (pw K a n) a) = K.mul (pw K (σ.f a) n) (σ.f a)
    rw [σ.mul, endo_pw a n]

theorem endo_sum_rng (g : Nat → R) : ∀ n, σ.f (sum (toSemi K) g (rng n)) = sum (toSemi K) (fun i => σ.f (g i)) (rng n)
  | 0 => σ.zero
  | n + 1 => by
    rw [sum_rng_succ, sum_rng_succ]
    show σ.f (K.add _ _) = K.add _ _
    rw [σ.add, endo_sum_rng g n]

theorem endo_ghost (k : Nat) (x : Nat → R) (n : Nat) : σ.f (ghost K k x n) = ghost K k (fun i => σ.f (x i)) n := by
  unfold ghost
  rw [endo_sum_rng]
  exact sum_rng_ext K _ _ (n + 1) (fun i _ => by
    show σ.f (K.mul _ _) = _
    rw [σ.mul, endo_pw, endo_pw, endo_castN])

/-- **Dwork step**: the next Witt coordinate exists. -/
theorem dwork_step (k : Nat) (hp : Prime1 (k + 1)) (hσ : ∀ a, Div K (castN K (k + 2)) 1 (sub K (σ.f a) (pw K a (k + 2))))
    (S : Nat → R) (n : Nat) (Φ : R) (hΦ : Div K (castN K (k + 2)) (n + 1) (sub K Φ (σ.f (ghost K k S n)))) :
    ∃ s, Φ = K.add (ghost K k (fun i => pw K (S i) (k + 2)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) s) := by
  rw [endo_ghost] at hΦ
  obtain ⟨t1, h1⟩ := hΦ
  obtain ⟨t2, h2⟩ := ghost_congr K k hp (fun i => σ.f (S i)) (fun i => pw K (S i) (k + 2)) n (fun i _ => hσ (S i))
  refine ⟨K.add t1 t2, ?_⟩
  have e1 : Φ = K.add (ghost K k (fun i => σ.f (S i)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) t1) := by
    rw [← h1]; unfold sub; lib_ring
  have e2 : ghost K k (fun i => σ.f (S i)) n
      = K.add (ghost K k (fun i => pw K (S i) (k + 2)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) t2) := by
    rw [← h2]; unfold sub; lib_ring
  rw [e1, e2]; lib_ring

end LibDworkStep

#print axioms LibDworkStep.endo_castN
#print axioms LibDworkStep.endo_pw
#print axioms LibDworkStep.endo_sum_rng
#print axioms LibDworkStep.endo_ghost
#print axioms LibDworkStep.dwork_step
