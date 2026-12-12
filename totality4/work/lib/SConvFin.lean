/-
  lib/SConvFin.lean — T46 shared library: finitely many convergent sequences have a common index
  (closeness space MetricTop.ESp).
    sconv_fin               x_k → L_k for every k < m ⇒ ∀ e > 0 ∃ N, ∀ k < m, ∀ n ≥ N, near e (x_k n) L_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SeqCont

namespace LibSConvFin
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont

variable {R : Type} (K : CRing R) (P : Pos K)
variable {α : Type} (S : ESp K P α)

/-- **A common index for finitely many limits.** -/
theorem sconv_fin (x : Nat → Nat → α) (L : Nat → α) : ∀ m, (∀ k, k < m → SConv K P S (x k) (L k)) →
    ∀ e, PosE K P e → ∃ N, ∀ k, k < m → ∀ n, N ≤ n → S.near e (x k n) (L k)
  | 0, _, _, _ => ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, h, e, he => by
    obtain ⟨N1, h1⟩ := sconv_fin x L m (fun k hk => h k (Nat.lt_succ_of_lt hk)) e he
    obtain ⟨N2, h2⟩ := h m (Nat.lt_succ_self m) e he
    refine ⟨N1 + N2, fun k hk n hn => ?_⟩
    cases Nat.lt_or_ge k m with
    | inl hl => exact h1 k hl n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
    | inr hg =>
      have q : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      rw [q]
      exact h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)

end LibSConvFin

#print axioms LibSConvFin.sconv_fin
