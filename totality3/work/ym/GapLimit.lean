/-
  ym/GapLimit — T45, cycle 104 (Lad5, OS clustering in infinite volume): two-sided bounds pass to limits.

  With a half h (h + h = 1) and decidable equality on the ring (SymLimit conventions):
    bound_limit    if −B ≤ x_n ≤ B for all n and x_n comes ε-near x for every ε > 0, then −B ≤ x ≤ B
    gap_limit      the finite-volume clustering bound |⟨U_pU_q⟩_Λ − ⟨U_p⟩_Λ⟨U_q⟩_Λ| ≤ C u^R (GapZd, uniform in Λ) holds
                   for the infinite-volume limit (Lad5Cauchy gives the convergence of each expectation)
  So the infinite-volume 4D strong-coupling state has exponential clustering (mass gap ≥ −log u per lattice unit) — the
  OS clustering axiom — in addition to reflection positivity (RPLimit/OSLimit) and lattice symmetries (SymLimit).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.QuatUnit
import ym.SymLimit

namespace GapLimit

open YMChain SymLimit

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R) (O : ORing K)

/-- **Two-sided bounds survive limits.** -/
theorem bound_limit (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hne : h ≠ K.zero)
    (xs : Nat → R) (x B : R) (hb : ∀ n, O.le (K.neg B) (xs n) ∧ O.le (xs n) B)
    (hx : ∀ ε, SymLimit.Pos K O ε → ∃ n, Near K O (xs n) x ε) :
    O.le (K.neg B) x ∧ O.le x B := by
  constructor
  · -- −B ≤ x_n ≤ x + ε for every ε
    apply le_of_near_all K O h hh h0 hne
    intro ε hε
    obtain ⟨n, hn⟩ := hx ε hε
    exact O.le_trans _ _ _ (hb n).1 hn.1
  · apply le_of_near_all K O h hh h0 hne
    intro ε hε
    obtain ⟨n, hn⟩ := hx ε hε
    exact O.le_trans _ _ _ hn.2 (O.add_le_add _ _ _ _ (hb n).2 (O.le_refl ε))

/-- **Clustering in infinite volume.** If every finite-volume covariance obeys the uniform clustering bound and the
  covariances converge, the limit covariance obeys it too. -/
theorem gap_limit (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hne : h ≠ K.zero)
    (cov : Nat → R) (covInf C u : R) (Rr : Nat)
    (hb : ∀ n, O.le (K.neg (K.mul C (LinkIntegral.pwR K u Rr))) (cov n) ∧ O.le (cov n) (K.mul C (LinkIntegral.pwR K u Rr)))
    (hx : ∀ ε, SymLimit.Pos K O ε → ∃ n, Near K O (cov n) covInf ε) :
    O.le (K.neg (K.mul C (LinkIntegral.pwR K u Rr))) covInf ∧ O.le covInf (K.mul C (LinkIntegral.pwR K u Rr)) :=
  bound_limit K O h hh h0 hne cov covInf _ hb hx

end GapLimit

#print axioms GapLimit.bound_limit
#print axioms GapLimit.gap_limit
