/-
  ym/OSLimit — T45, cycle 2 (towards (A)): reflection positivity survives the continuum limit.

  Over an ordered commutative ring (YMChain.ORing), with x < y meaning x ≤ y ∧ x ≠ y:
    nonneg_of_approx   if every x_n ≥ 0 and for every ε > 0 some x_n < x + ε, then x ≥ 0
    rp_limit           if every lattice spacing gives a reflection-positive form
                       (∀ c, Q_n(c) ≥ 0) and Q_n(c) approaches Q(c) in this one-sided sense,
                       then Q is reflection positive
    rp_limit_kernel    the same for Gram kernels Σ_{x,y} F(x) F(y) K_n(x, y) (YMChain.rp_nonneg at
                       every spacing, positivity of the limit)
  So OS positivity of a continuum limit is automatic once the correlation functions converge:
  the remaining parts of (A) are existence of the limit (tightness / uniform bounds) and
  Euclidean invariance.

  The case split on x = 0 uses a DecidableEq instance on the ring (no classical axiom).
  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace OSLimit

open YMChain

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R) (O : ORing K)

def Lt (x y : R) : Prop := O.le x y ∧ x ≠ y

omit [DecidableEq R] in
/-- `x ≤ 0` gives `0 ≤ -x`. -/
theorem neg_nonneg (x : R) (h : O.le x K.zero) : O.le K.zero (K.neg x) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x))
  rw [K.add_neg, K.zero_add] at this
  exact this

omit [DecidableEq R] in
theorem neg_ne_zero (x : R) (h : x ≠ K.zero) : K.neg x ≠ K.zero := fun hn => by
  apply h
  have e : K.add x (K.neg x) = K.zero := K.add_neg x
  rw [hn, DetChain.add_zero'] at e
  exact e

/-- **Nonnegativity passes to limits.** -/
theorem nonneg_of_approx (xs : Nat → R) (x : R) (hn : ∀ n, O.le K.zero (xs n))
    (happ : ∀ ε, Lt K O K.zero ε → ∃ n, Lt K O (xs n) (K.add x ε)) : O.le K.zero x := by
  cases O.le_total K.zero x with
  | inl h => exact h
  | inr h =>
    by_cases hx : x = K.zero
    · rw [hx]; exact O.le_refl _
    · have hε : Lt K O K.zero (K.neg x) := ⟨neg_nonneg K O x h, fun e => neg_ne_zero K x hx e.symm⟩
      obtain ⟨n, hle, hne⟩ := happ (K.neg x) hε
      rw [K.add_neg] at hle hne
      exact absurd (O.le_antisymm _ _ hle (hn n)) hne

/-- **Reflection positivity of the limit form.** `Q n c` is the lattice form at spacing `n`
    (for instance `Σ c_i c_j ⟨θ F_i F_j⟩`), `Q∞ c` the limit. -/
theorem rp_limit {Cf : Type} (Q : Nat → Cf → R) (Qlim : Cf → R)
    (hpos : ∀ n c, O.le K.zero (Q n c))
    (happ : ∀ c ε, Lt K O K.zero ε → ∃ n, Lt K O (Q n c) (K.add (Qlim c) ε)) (c : Cf) :
    O.le K.zero (Qlim c) :=
  nonneg_of_approx K O (fun n => Q n c) (Qlim c) (fun n => hpos n c) (happ c)

/-- **Gram kernels at every spacing give a positive limit.** At spacing `n` the crossing kernel is a
    Gram kernel with nonnegative coefficients (YMChain.rp_nonneg); if the reflection-positivity
    sums approach `S F`, then `S F ≥ 0`. -/
theorem rp_limit_kernel {X : Type} (Ln : Nat → List (R × (X → R))) (P : Positivity K)
    (hP : ∀ r, P.nn r → O.le K.zero r) (xs : List X)
    (hL : ∀ n, AllNN K P (Ln n)) (S : (X → R) → R)
    (happ : ∀ F ε, Lt K O K.zero ε → ∃ n,
      Lt K O (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (ker K (Ln n) x y)) xs) xs)
        (K.add (S F) ε)) (F : X → R) :
    O.le K.zero (S F) :=
  nonneg_of_approx K O _ (S F) (fun n => hP _ (rp_nonneg K P F xs (Ln n) (hL n))) (happ F)

end OSLimit

#print axioms OSLimit.neg_nonneg
#print axioms OSLimit.neg_ne_zero
#print axioms OSLimit.nonneg_of_approx
#print axioms OSLimit.rp_limit
#print axioms OSLimit.rp_limit_kernel
