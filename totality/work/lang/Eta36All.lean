/-
  lang/Eta36All — T47, cycle 593: **36a: η(6z)⁴ = Σ_{x ≡ 1 (3)} x q^(x² + 3y²) at every coefficient**:
    etaC36 n = c3 n   for every n
  (odd n: All36; even n ≥ 2: both 0, Even36 and Orb36; n = 0: both 0). The n < 200 evaluation row theta-eta for 36a, now at every n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Orb36

namespace Theta36

open DetChain YMChain FiniteRecChain HeckeMult Hecke32 Hecke36

theorem nat_parity : ∀ n : Nat, (∃ s, n = 2 * s + 1) ∨ (∃ t, n = 2 * t)
  | 0 => Or.inr ⟨0, rfl⟩
  | n + 1 => by
    rcases nat_parity n with ⟨s, hs⟩ | ⟨t, ht⟩
    · exact Or.inr ⟨s + 1, by rw [hs]; lib_nat⟩
    · exact Or.inl ⟨t, by rw [ht]⟩

theorem etaC36_zero : etaC36 0 = 0 := by
  show Trunc.nth Z (2 * 0 + 1) ((Trunc.TR Z (2 * 0 + 1)).mul (Trunc.qe Z (2 * 0 + 1)) _) 0 = 0
  rw [Trunc.nth_qmul Z (2 * 0 + 1) _ 0 (Nat.zero_lt_succ 0)]; rfl

theorem c3_zero : c3 0 = 0 := by
  show Z.add (Z.add (F3 0 (0, 0)) Z.zero) Z.zero = 0
  unfold F3
  by_cases h : P3 0 (0, 0)
  · rw [ite_pos' _ _ h]; rfl
  · rw [ite_neg' _ _ h]; rfl

/-- **η(6z)⁴ = Σ_{x≡1 (3)} x q^(x²+3y²) at every n.** -/
theorem eta36_all (n : Nat) : etaC36 n = c3 n := by
  rcases nat_parity n with ⟨s, hs⟩ | ⟨t, ht⟩
  · rw [hs]; exact eta36_odd s
  · cases t with
    | zero => rw [ht]; exact etaC36_zero.trans c3_zero.symm
    | succ t =>
      rw [ht, show 2 * (t + 1) = 2 * t + 1 + 1 by lib_nat, etaC36_even, show 2 * t + 1 + 1 = 2 * (t + 1) by lib_nat, c3_even]

end Theta36

#print axioms Theta36.nat_parity
#print axioms Theta36.etaC36_zero
#print axioms Theta36.c3_zero
#print axioms Theta36.eta36_all
