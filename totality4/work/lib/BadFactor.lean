/-
  lib/BadFactor.lean — T46 shared library, cycle 221: prime factor of a "bad" residue — the common step of Dirichlet-type infinitude proofs.

    bad_factor       if G (a Bool on residues mod m) contains 1 and is closed under products:  N > 0, ¬G(N mod m) ⇒ ∃ prime q ∣ N, ¬G(q mod m)
    not_one_factor   m ≥ 2, N mod m ≠ 1 ⇒ ∃ prime q ∣ N, q mod m ≠ 1
    not_one_factor_Pr  the same in FTAChain form (Pr, Dv, rem)
    two_class        all prime factors have q mod m ∈ {1, r} and N mod m ≠ 1 ⇒ ∃ prime q ∣ N, q mod m = r
  (Does at once the per-modulus inductions of agent1 lang/Inf4mod5.has4, Inf5mod8, Inf7mod12 ….)
  Lean 4 core only, no axioms.
-/
import lib.PrimeBridge

namespace LibBadFactor
open LibMod LibPrimePow LibBoolNat

theorem bad_factor {m : Nat} (hm : 0 < m) (G : Nat → Bool) (hG1 : G (md m 1) = true)
    (hGmul : ∀ a b, G (md m a) = true → G (md m b) = true → G (md m (a * b)) = true) :
    ∀ F N, N ≤ F → 0 < N → G (md m N) = false → ∃ q, Prime q ∧ q ∣ N ∧ G (md m q) = false
  | 0, N, hF, hN, _ => absurd (Nat.lt_of_lt_of_le hN hF) (Nat.lt_irrefl 0)
  | F + 1, N, hF, hN, hG => by
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ n =>
    cases n with
    | zero => rw [hG1] at hG; exact Bool.noConfusion hG
    | succ n =>
    obtain ⟨q, hq, ⟨c, hc⟩⟩ := exists_prime_dvd (n + 1 + 1) (n + 1 + 1) (Nat.le_refl _)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    cases hgq : G (md m q)
    · exact ⟨q, hq, ⟨c, hc⟩, hgq⟩
    · have hc0 : 0 < c := by
        cases c with
        | zero => rw [show q * 0 = 0 by lib_nat] at hc; exact Nat.noConfusion hc
        | succ c => exact Nat.succ_le_succ (Nat.zero_le c)
      have hcN : c < n + 1 + 1 := by
        rw [hc]
        have h2 : 2 ≤ q := hq.1
        obtain ⟨t, rfl⟩ := LibNatSub.le_ex h2
        obtain ⟨u, rfl⟩ : ∃ u, c = u + 1 := ⟨c - 1, (LibNatSub.sub_add hc0).symm⟩
        show u + 1 + 1 ≤ (2 + t) * (u + 1); lib_nat_le
      cases hgc : G (md m c)
      · obtain ⟨q', hq', hd', hg'⟩ := bad_factor hm G hG1 hGmul F c
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hcN hF)) hc0 hgc
        exact ⟨q', hq', LibGcd.dvd_trans' hd' ⟨q, by rw [hc]; lib_nat⟩, hg'⟩
      · have := hGmul q c hgq hgc
        rw [← hc, hG] at this; exact Bool.noConfusion this

theorem not_one_factor {m N : Nat} (hm : 2 ≤ m) (hN : 0 < N) (h : md m N ≠ 1) :
    ∃ q, Prime q ∧ q ∣ N ∧ md m q ≠ 1 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have h1 : md m 1 = 1 := md_of_lt hm0 hm
  obtain ⟨q, hq, hd, hg⟩ := bad_factor hm0 (fun x => Nat.beq x 1)
    (by show Nat.beq (md m 1) 1 = true; rw [h1]; rfl)
    (fun a b ha hb => by
      show Nat.beq (md m (a * b)) 1 = true
      rw [md_mul hm0, beq_eq ha, beq_eq hb, show 1 * 1 = 1 from rfl, h1]; rfl)
    N N (Nat.le_refl N) hN (ne_beq h)
  exact ⟨q, hq, hd, beq_ne hg⟩

theorem two_class {m N r : Nat} (hm : 2 ≤ m) (hN : 0 < N) (h : md m N ≠ 1)
    (hall : ∀ q, Prime q → q ∣ N → md m q = 1 ∨ md m q = r) : ∃ q, Prime q ∧ q ∣ N ∧ md m q = r := by
  obtain ⟨q, hq, hd, hg⟩ := not_one_factor hm hN h
  cases hall q hq hd with
  | inl e => exact absurd e hg
  | inr e => exact ⟨q, hq, hd, e⟩

/-- FTAChain form. -/
theorem not_one_factor_Pr {m' N : Nat} (hm : 1 ≤ m') (hN : 0 < N) (h : FTAChain.rem (m' + 1) N ≠ 1) :
    ∃ q, FTAChain.Pr q ∧ FTAChain.Dv q N ∧ FTAChain.rem (m' + 1) q ≠ 1 := by
  rw [LibFTAB.rem_eq_md] at h
  obtain ⟨q, hq, ⟨c, hc⟩, hg⟩ := not_one_factor (Nat.succ_le_succ hm) hN h
  exact ⟨q, LibPrimeB.Pr_of_prime hq, ⟨c, by rw [hc]; lib_nat⟩, by rw [LibFTAB.rem_eq_md]; exact hg⟩

end LibBadFactor

#print axioms LibBadFactor.bad_factor
#print axioms LibBadFactor.two_class
#print axioms LibBadFactor.not_one_factor_Pr

#print axioms LibBadFactor.not_one_factor
