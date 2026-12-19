/-
  lib/WittGhostInjS.lean — T46 shared library: over a commutative ring up to equivalence in which p is cancellable
  (p a ≈ 0 ⇒ a ≈ 0), Witt vectors with equivalent ghost components have equivalent coordinates.
    eq_of_sub_s, sub_of_eq_s, add_cancel_s, pw_cancel_s      ring facts up to equivalence
    ghost_step_s      x_i ≈ y_i (i < n) and w_n(x) ≈ w_n(y)  ⇒  x_n ≈ y_n
    ghost_inj_s       w_m(x) ≈ w_m(y) for m < N  ⇒  x_i ≈ y_i for i < N
  Here p = k + 2.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittGhostHm

namespace LibWittGhostInjS
open DetChain LibRing LibCReal LibSRingEv LibWittGhostS

variable {T : Type} (S : SRing T)

theorem eq_of_sub_s (a b : T) (h : S.eqv (S.add a (S.neg b)) S.zero) : S.eqv a b :=
  S.symm (S.trans (S.symm (neg_neg_s S b)) (S.trans (S.neg_congr (neg_unique S a (S.neg b) h)) (neg_neg_s S a)))

theorem sub_of_eq_s (a b : T) (h : S.eqv a b) : S.eqv (S.add a (S.neg b)) S.zero :=
  S.trans (S.add_congr h (S.refl _)) (S.add_neg b)

theorem add_cancel_s (A A' u v : T) (hA : S.eqv A A') (h : S.eqv (S.add A u) (S.add A' v)) : S.eqv u v := by
  have l : ∀ w, S.eqv (S.add (S.neg A) (S.add A w)) w := fun w =>
    S.trans (S.symm (S.add_assoc _ _ _)) (S.trans (S.add_congr (S.trans (S.add_comm _ _) (S.add_neg A)) (S.refl _))
      (S.zero_add w))
  exact S.trans (S.symm (l u)) (S.trans (S.add_congr (S.refl _) (S.trans h (S.add_congr (S.symm hA) (S.refl _)))) (l v))

theorem pw_cancel_s (q : T) (hq : ∀ a, S.eqv (S.mul q a) S.zero → S.eqv a S.zero) :
    ∀ n a, S.eqv (S.mul (pwS S q n) a) S.zero → S.eqv a S.zero
  | 0, a, h => S.trans (S.symm (S.one_mul a)) h
  | n + 1, a, h => hq a (pw_cancel_s q hq n (S.mul q a) (S.trans (S.symm (S.mul_assoc _ _ _)) h))

theorem mul_sub_s (c a b : T) (h : S.eqv (S.mul c a) (S.mul c b)) : S.eqv (S.mul c (S.add a (S.neg b))) S.zero :=
  S.trans (S.distrib _ _ _) (S.trans (S.add_congr h (mul_neg_s S c b)) (S.add_neg _))

variable (k : Nat) (hq : ∀ a, S.eqv (S.mul (natS S (k + 2)) a) S.zero → S.eqv a S.zero)

include hq in
theorem ghost_step_s (x y : Nat → T) (n : Nat) (hprev : ∀ i, i < n → S.eqv (x i) (y i))
    (hg : S.eqv (ghostS S k x n) (ghostS S k y n)) : S.eqv (x n) (y n) := by
  let q := natS S (k + 2)
  have hA : S.eqv (sumR S (fun i => S.mul (pwS S q i) (pwS S (x i) (Nat.pow (k + 2) (n - i)))) n)
      (sumR S (fun i => S.mul (pwS S q i) (pwS S (y i) (Nat.pow (k + 2) (n - i)))) n) :=
    sumR_congr S _ _ n (fun i hi => S.mul_congr (S.refl _) (pwS_congr S (hprev i hi) _))
  have hl : ∀ z : Nat → T, S.eqv (S.mul (pwS S q n) (pwS S (z n) (Nat.pow (k + 2) (n - n)))) (S.mul (pwS S q n) (z n)) :=
    fun z => by rw [Nat.sub_self]; exact S.mul_congr (S.refl _) (S.one_mul _)
  have h1 : S.eqv (S.mul (pwS S q n) (x n)) (S.mul (pwS S q n) (y n)) :=
    S.trans (S.symm (hl x)) (S.trans (add_cancel_s S _ _ _ _ hA hg) (hl y))
  exact eq_of_sub_s S _ _ (pw_cancel_s S q hq n _ (mul_sub_s S _ _ _ h1))

include hq in
/-- **Equivalent ghost components give equivalent coordinates.** -/
theorem ghost_inj_s (x y : Nat → T) : ∀ N, (∀ m, m < N → S.eqv (ghostS S k x m) (ghostS S k y m)) →
    ∀ i, i < N → S.eqv (x i) (y i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    have ih := ghost_inj_s x y N (fun m hm => h m (Nat.lt_succ_of_lt hm))
    match Nat.le.dest (Nat.le_of_lt_succ hi) with
    | ⟨0, hd⟩ =>
      have e : i = N := hd
      rw [e]
      exact ghost_step_s S k hq x y N ih (h N (Nat.lt_succ_self N))
    | ⟨d + 1, hd⟩ => exact ih i (Nat.le.intro (show i + 1 + d = N by rw [← hd]; show i + 1 + d = i + (d + 1); lib_nat))

end LibWittGhostInjS

#print axioms LibWittGhostInjS.eq_of_sub_s
#print axioms LibWittGhostInjS.sub_of_eq_s
#print axioms LibWittGhostInjS.add_cancel_s
#print axioms LibWittGhostInjS.pw_cancel_s
#print axioms LibWittGhostInjS.mul_sub_s
#print axioms LibWittGhostInjS.ghost_step_s
#print axioms LibWittGhostInjS.ghost_inj_s
