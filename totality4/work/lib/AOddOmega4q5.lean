/-
  lib/AOddOmega4q5.lean — T46 shared library (an odd perfect number with four prime factors is divisible by 15):
    step2         P, b even, b < P  ⇒  P = b + 2 ∨ b + 4 ≤ P
    four_q5       p < q < r < s odd primes, σ(p^a q^b r^c s^d) = 2 p^a q^b r^c s^d  ⇒  p = 3 and q = 5
                  (p ≥ 5: no3_lt7;  q ≥ 11: four_q_le7;  q = 7: r ≤ 13 (four_37_r_le13), then
                   (7, 11): s ≤ 23 (AOddPerfect4S): s = 13, 17 (AOddPerfect37, 371117), s = 19, 23 (has_one4);
                   (7, 13): s ≤ 19: s = 17 (AOddPerfect37), s = 19 (AOddPerfect371319))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect371319
import lib.AOddPerfect4S
import lib.AOddHasOne4
import lib.AOddPerfect4Bound

namespace LibAOddOmega4q5
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddEuler LibAOddPerfect3Class

theorem step2 {P b : Nat} (hP : ∃ c, P = 2 * c) (hb : ∃ c, b = 2 * c) (h : b < P) : P = b + 2 ∨ b + 4 ≤ P := by
  obtain ⟨c, hc⟩ := hP; obtain ⟨d, hd⟩ := hb
  subst hc; subst hd
  have hdc : d < c := by
    cases Nat.lt_or_ge d c with
    | inl hl => exact hl
    | inr hg => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 hg)) (Nat.lt_irrefl _)
  obtain ⟨k, hk⟩ := Nat.le.dest hdc
  cases k with
  | zero => exact Or.inl (by rw [← hk]; lib_nat)
  | succ k => exact Or.inr (Nat.le.intro (k := 2 * k) (by rw [← hk]; lib_nat))

theorem lt2 {P b : Nat} (h : b + 4 ≤ P) : b + 2 < P :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) b) h

theorem np9 : ¬ LibPrimePow.Prime 9 := comp 3 3 rfl (by decide) (by decide)
theorem np15 : ¬ LibPrimePow.Prime 15 := comp 3 5 rfl (by decide) (by decide)
theorem np21 : ¬ LibPrimePow.Prime 21 := comp 3 7 rfl (by decide) (by decide)
theorem np25 : ¬ LibPrimePow.Prime 25 := comp 5 5 rfl (by decide) (by decide)
theorem np27 : ¬ LibPrimePow.Prime 27 := comp 3 9 rfl (by decide) (by decide)

abbrev Perf (L : List (Nat × Nat)) : Prop := LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int)

/-- The case q = 7, r = 11. -/
theorem case_7_11 (a b c P4 d : Nat) (hp : primesP [(2, a), (6, b), (10, c), (P4, d)])
    (hc : chainP [(2, a), (6, b), (10, c), (P4, d)]) (ho : oddsP [(2, a), (6, b), (10, c), (P4, d)])
    (h : Perf [(2, a), (6, b), (10, c), (P4, d)]) : False := by
  have hw := hp.2.2.2.1
  rcases step2 ho.2.2.2.1 ⟨5, rfl⟩ hc.2.2.1 with e | h1
  · have e' : P4 = 12 := e; subst e'
    exact LibAOddPerfect37.not_perfect_371113 a b c d (by rw [← LibAOddPerfect37.nvalM]; exact h)
  rcases step2 ho.2.2.2.1 ⟨6, rfl⟩ (lt2 h1) with e | h2
  · have e' : P4 = 14 := e; subst e'; exact np15 hw
  rcases step2 ho.2.2.2.1 ⟨7, rfl⟩ (lt2 h2) with e | h3
  · have e' : P4 = 16 := e; subst e'
    exact LibAOddPerfect371117.not_perfect_371117 a b c d (by rw [← LibAOddPerfect371117.nval4]; exact h)
  rcases step2 ho.2.2.2.1 ⟨8, rfl⟩ (lt2 h3) with e | h4
  · have e' : P4 = 18 := e; subst e'
    exact LibAOddHasOne4.has_one4 _ hp (chain_distinct _ hc) ho ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, trivial⟩ h
  rcases step2 ho.2.2.2.1 ⟨9, rfl⟩ (lt2 h4) with e | h5
  · have e' : P4 = 20 := e; subst e'; exact np21 hw
  rcases step2 ho.2.2.2.1 ⟨10, rfl⟩ (lt2 h5) with e | h6
  · have e' : P4 = 22 := e; subst e'
    exact LibAOddHasOne4.has_one4 _ hp (chain_distinct _ hc) ho ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩, trivial⟩ h
  rcases step2 ho.2.2.2.1 ⟨11, rfl⟩ (lt2 h6) with e | h7
  · have e' : P4 = 24 := e; subst e'; exact np25 hw
  rcases step2 ho.2.2.2.1 ⟨12, rfl⟩ (lt2 h7) with e | h8
  · have e' : P4 = 26 := e; subst e'; exact np27 hw
  exact LibAOddPerfect4S.four_7_11_s_le23 (2, a) (6, b) (10, c) (P4, d) [] hp hc rfl rfl rfl h8 trivial h

/-- The case q = 7, r = 13. -/
theorem case_7_13 (a b c P4 d : Nat) (hp : primesP [(2, a), (6, b), (12, c), (P4, d)])
    (hc : chainP [(2, a), (6, b), (12, c), (P4, d)]) (ho : oddsP [(2, a), (6, b), (12, c), (P4, d)])
    (h : Perf [(2, a), (6, b), (12, c), (P4, d)]) : False := by
  have hw := hp.2.2.2.1
  rcases step2 ho.2.2.2.1 ⟨6, rfl⟩ hc.2.2.1 with e | h1
  · have e' : P4 = 14 := e; subst e'; exact np15 hw
  rcases step2 ho.2.2.2.1 ⟨7, rfl⟩ (lt2 h1) with e | h2
  · have e' : P4 = 16 := e; subst e'
    exact LibAOddPerfect37.not_perfect_371317 a b c d (by rw [← LibAOddPerfect37.nvalN]; exact h)
  rcases step2 ho.2.2.2.1 ⟨8, rfl⟩ (lt2 h2) with e | h3
  · have e' : P4 = 18 := e; subst e'
    exact LibAOddPerfect371319.not_perfect_371319 a b c d (by rw [← LibAOddPerfect371319.nvalK]; exact h)
  rcases step2 ho.2.2.2.1 ⟨9, rfl⟩ (lt2 h3) with e | h4
  · have e' : P4 = 20 := e; subst e'; exact np21 hw
  exact LibAOddPerfect4S.four_7_13_s_le19 (2, a) (6, b) (12, c) (P4, d) [] hp hc rfl rfl rfl h4 trivial h

/-- **A four-factor odd perfect number has p = 3 and q = 5.** -/
theorem four_q5 (P1 a P2 b P3 c P4 d : Nat) (hp : primesP [(P1, a), (P2, b), (P3, c), (P4, d)])
    (hc : chainP [(P1, a), (P2, b), (P3, c), (P4, d)]) (ho : oddsP [(P1, a), (P2, b), (P3, c), (P4, d)])
    (h : Perf [(P1, a), (P2, b), (P3, c), (P4, d)]) : P1 = 2 ∧ P2 = 4 := by
  -- p = 3
  have hP1 : P1 = 2 := by
    obtain ⟨c1, hc0⟩ := ho.1
    have hc1 : P1 = 2 * c1 := hc0
    have h1 : 1 ≤ P1 := Nat.le_of_lt_succ hp.1.1
    cases c1 with
    | zero => rw [hc1] at h1; exact absurd h1 (by decide)
    | succ c1 => cases c1 with
      | zero => exact hc1
      | succ c1 =>
        have h4 : 4 ≤ P1 := by rw [hc1]; exact Nat.le.intro (k := 2 * c1) (by lib_nat)
        exact absurd h (no3_lt7 (P1, a) [(P2, b), (P3, c), (P4, d)] hp hc h4 trivial)
  subst hP1
  refine ⟨rfl, ?_⟩
  rcases step2 ho.2.1 ⟨1, rfl⟩ hc.1 with e | h1
  · exact e
  rcases step2 ho.2.1 ⟨2, rfl⟩ (lt2 h1) with e | h2
  · -- q = 7
    have e' : P2 = 6 := e; subst e'
    rcases step2 ho.2.2.1 ⟨3, rfl⟩ hc.2.1 with e | g1
    · have e' : P3 = 8 := e; subst e'; exact absurd hp.2.2.1 np9
    rcases step2 ho.2.2.1 ⟨4, rfl⟩ (lt2 g1) with e | g2
    · have e' : P3 = 10 := e; subst e'; exact (case_7_11 a b c P4 d hp hc ho h).elim
    rcases step2 ho.2.2.1 ⟨5, rfl⟩ (lt2 g2) with e | g3
    · have e' : P3 = 12 := e; subst e'; exact (case_7_13 a b c P4 d hp hc ho h).elim
    rcases step2 ho.2.2.1 ⟨6, rfl⟩ (lt2 g3) with e | g4
    · have e' : P3 = 14 := e; subst e'; exact absurd hp.2.2.1 np15
    exact absurd h (LibAOddPerfect4Bound.four_37_r_le13 (2, a) (6, b) (P3, c) [(P4, d)] hp hc rfl rfl g4 trivial)
  rcases step2 ho.2.1 ⟨3, rfl⟩ (lt2 h2) with e | h3
  · have e' : P2 = 8 := e; subst e'; exact absurd hp.2.1 np9
  exact absurd h (LibAOddPerfectSmallOmega.four_q_le7 (2, a) (P2, b) [(P3, c), (P4, d)] hp hc rfl h3 trivial)

end LibAOddOmega4q5

#print axioms LibAOddOmega4q5.step2
#print axioms LibAOddOmega4q5.case_7_11
#print axioms LibAOddOmega4q5.case_7_13
#print axioms LibAOddOmega4q5.four_q5

#print axioms LibAOddOmega4q5.lt2
#print axioms LibAOddOmega4q5.np9
#print axioms LibAOddOmega4q5.np15
#print axioms LibAOddOmega4q5.np21
#print axioms LibAOddOmega4q5.np25
#print axioms LibAOddOmega4q5.np27
