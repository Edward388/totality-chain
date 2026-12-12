/-
  lang/FinCyclo — T43, cycle 93: roots of unity in every finite field, and residue degree 2 in ℚ(ζ_N).

    cyclo_ff     for every FF of order q:  𝔽_q has an element of order N + 1  ⇔  N + 1 | q − 1
    cyclo_p2     for every odd prime p:    𝔽_{p²} has an element of order N + 1  ⇔  N + 1 | p² − 1
  So a prime p ∤ N has residue degree f ≤ 2 in ℚ(ζ_N) (𝔽_{p²} ⊇ ℤ[ζ_N]/𝔭) exactly when p² ≡ 1 (mod N): the Frobenius of p
  in (ℤ/N)^× has order dividing 2 — GL1 reciprocity for ℚ(ζ_N) at the level of residue degrees (PrimRoot.cyclo_N is f = 1).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.FinCyclic
import lang.Fq2Inst

namespace FinCyclo

open FTAChain ZMod YMChain FinField OrdMul

theorem cyclo_ff {R : Type} [DecidableEq R] (F : FF R) (N : Nat) :
    (∃ y, Ord F.K y (N + 1)) ↔ (N + 1) ∣ 2 * F.h :=
  ⟨fun ⟨y, hy⟩ => by
    have hy0 : y ≠ F.K.zero := fun e => by
      have h := hy.1
      rw [e] at h
      exact FinConic.one_ne_zero F (h.symm.trans (HasseCM.pw_zero_succ F.K N))
    exact hy.2 _ (FinCyclic.fermat_ff F y hy0),
   fun hd => FinCyclic.ord_of_dvd_ff F (N + 1) (N + 1) (Nat.le_refl _) hd⟩

theorem two_h (k : Nat) : 2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) = (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) - 1 := by
  rw [show (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) = 2 * ((2 * k + 1 + 1 + 1 + 1) * (k + 1)) + 1 by lib_nat]
  rfl

/-- **Residue degree ≤ 2 in ℚ(ζ_{N+1})**: 𝔽_{p²} contains an element of order N + 1 iff N + 1 | p² − 1. -/
theorem cyclo_p2 (k : Nat) (hpr : ∀ d, Dv d (2 * k + 1 + 1 + 1) → d = 1 ∨ d = 2 * k + 1 + 1 + 1) (n : Zp (2 * k + 1 + 1))
    (hn : Frobenius.pw (ring (2 * k + 1 + 1)) n (k + 1) = (ring (2 * k + 1 + 1)).neg (ring (2 * k + 1 + 1)).one) (N : Nat) :
    (∃ y, Ord (Fq2.G2 (2 * k + 1) n) y (N + 1)) ↔ (N + 1) ∣ (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1 + 1) - 1 := by
  rw [← two_h k]
  exact cyclo_ff (Fq2Inst.ffq k hpr n hn) N

end FinCyclo

#print axioms FinCyclo.cyclo_ff
#print axioms FinCyclo.two_h
#print axioms FinCyclo.cyclo_p2
