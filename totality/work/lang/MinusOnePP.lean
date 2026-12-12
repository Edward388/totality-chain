/-
  lang/MinusOnePP — T43, cycle 416: **for every prime power ℓ^(e+1) there are infinitely many primes p ≡ −1 (mod ℓ^(e+1)).**

  ℓ odd: ChebPowAll.inf_powall. ℓ = 2: e + 1 ≤ 2 from InfInert.inf_inert (p ≡ 3 mod 4), e + 1 ≥ 3 from Two2Inf.inf_2pow.
  One statement for all prime powers (the Euclid-type class −1; with InfCycloPow the class +1 as well).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.ChebPowAll
import lang.Two2Inf
import lang.InfInert
import lib.Semi

namespace MinusOnePP

open FTAChain

theorem inf_m1_pp (l e : Nat) (h2 : 2 ≤ l) (hpr : ∀ k, Dv k l → k = 1 ∨ k = l) (B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ Dv (l ^ (e + 1)) (p + 1) := by
  rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨i, hi⟩
  · -- l = 2
    have hl : l = 2 := by
      cases hpr 2 ⟨i, by rw [hi]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    subst hl
    match e with
    | 0 =>
      obtain ⟨k, hk, hB⟩ := InfInert.inf_inert B
      exact ⟨_, hk, hB, ⟨2 * k + 2, by show 2 * (2 * k) + 1 + 1 + 1 + 1 = (2 * k + 2) * (1 * 2); lib_nat⟩⟩
    | 1 =>
      obtain ⟨k, hk, hB⟩ := InfInert.inf_inert B
      exact ⟨_, hk, hB, ⟨k + 1, by show 2 * (2 * k) + 1 + 1 + 1 + 1 = (k + 1) * (1 * 2 * 2); lib_nat⟩⟩
    | j + 2 => exact Two2.inf_2pow j B
  · match i, hi with
    | 0, hi => rw [hi] at h2; exact absurd h2 (Nat.not_succ_le_self 1)
    | m + 1, hi =>
      have hl : l = 2 * m + 1 + 1 + 1 := by rw [hi]; lib_nat
      subst hl
      exact Cheb.inf_powall m hpr e B

end MinusOnePP

#print axioms MinusOnePP.inf_m1_pp
