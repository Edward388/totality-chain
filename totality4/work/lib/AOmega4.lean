/-
  lib/AOmega4.lean — T46 shared library (Sylvester: an odd perfect number has at least five distinct prime factors):
    dispatch        a Boolean table over k ≤ N: k ∈ list, or k ≤ lo, or k + 1 composite, or k odd
    no_omega4       p < q < r < s odd primes, exponents ≥ 1  ⇒  p^a q^b r^c s^d is not perfect
                    (four_q5: p = 3, q = 5;  four_35_r_le29: r ≤ 29;  r = 7: ASigLower.no_357s;
                     r = 11: ANoSets (s = 13, 17, 19), AOmega4r11 (s ≥ 23);  r = 13: AOmega4r13;
                     r = 17, 19, 23, 29: AOddPerfect4S bounds s, then the certificate tables of AOmega4Fin)
    omega_ge5       with ω ≥ 4 (AOddOmega4): an odd perfect number has at least 5 distinct prime factors
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega4Fin
import lib.AOmega4r13
import lib.AOddOmega4q5
import lib.AOddOmega4

namespace LibAOmega4
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibAPowCycle LibANoSets LibABoxCheck

def goodL : List Nat → Nat → Bool
  | [], _ => false
  | x :: L, k => Nat.beq k x || goodL L k

theorem good_cons {x k : Nat} {L : List Nat} (h : goodL (x :: L) k = true) : k = x ∨ goodL L k = true := by
  cases hb : Nat.beq k x with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true hb)
  | false =>
    have h' : (Nat.beq k x || goodL L k) = true := h
    rw [hb] at h'
    exact Or.inr h'

theorem not_even_odd {k : Nat} (hk : Nat.beq (k % 2) 1 = true) (he : ∃ t, k = 2 * t) : False := by
  obtain ⟨t, ht⟩ := he
  have e : k % 2 = 0 := by rw [ht]; exact LibABoxCheck.mod_lin (m := 2) (k := t) (r := 0) (by decide) (by decide)
  have e1 : k % 2 = 1 := Nat.eq_of_beq_eq_true hk
  rw [e] at e1
  exact Nat.noConfusion e1

/-- **Table dispatch:** the prime P-values in (lo, N] that are even all lie in the list. -/
theorem dispatch (L : List Nat) (lo N : Nat)
    (ht : allBelow (fun k => goodL L k || Nat.ble k lo || LibClassOneData.compB (k + 1) || Nat.beq (k % 2) 1) N = true)
    (k : Nat) (hkN : k ≤ N) (hlo : lo < k) (hp : LibPrimePow.Prime (k + 1)) (he : ∃ t, k = 2 * t) :
    goodL L k = true := by
  have hf := allBelow_spec _ N ht k hkN
  cases hg : goodL L k with
  | true => rfl
  | false =>
    rw [hg] at hf
    have hf' : (Nat.ble k lo || LibClassOneData.compB (k + 1) || Nat.beq (k % 2) 1) = true := hf
    rcases LibAOmega4Fin.or_split3 hf' with h1 | h2 | h3
    · exact absurd (Nat.lt_of_lt_of_le hlo (Nat.le_of_ble_eq_true h1)) (Nat.lt_irrefl _)
    · exact (LibClassOneData.not_prime_of h2 hp).elim
    · exact (not_even_odd h3 he).elim

/-- **No odd perfect number has exactly four distinct prime factors.** -/
theorem no_omega4 (P1 a P2 b P3 c P4 d : Nat) (hp : primesP [(P1, a), (P2, b), (P3, c), (P4, d)])
    (hc : LibAOddPerfectNo3.chainP [(P1, a), (P2, b), (P3, c), (P4, d)])
    (ho : oddsP [(P1, a), (P2, b), (P3, c), (P4, d)]) (hpos : posE [(P1, a), (P2, b), (P3, c), (P4, d)]) :
    ¬ Perf [(P1, a), (P2, b), (P3, c), (P4, d)] := fun h => by
  obtain ⟨e1, e2⟩ := LibAOddOmega4q5.four_q5 P1 a P2 b P3 c P4 d hp hc ho h
  subst e1; subst e2
  have hd := LibAOddPerfectNo3.chain_distinct _ hc
  have h4 : 4 < P3 := hc.2.1
  have h34 : P3 < P4 := hc.2.2.1
  have hS := hp.2.2.2.1
  have hSe := ho.2.2.2.1
  -- r ≤ 29
  have hr29 : P3 ≤ 29 := by
    cases Nat.lt_or_ge P3 30 with
    | inl hl => exact Nat.le_of_lt_succ hl
    | inr hg =>
      exact (LibAOddPerfect4Bound.four_35_r_le29 (2, a) (4, b) (P3, c) [(P4, d)] hp hc rfl rfl hg trivial h).elim
  have hg := dispatch [6, 10, 12, 16, 18, 22, 28] 4 29 (by decide) P3 hr29 h4 hp.2.2.1 ho.2.2.1
  rcases good_cons hg with e | hg
  · subst e
    exact LibASigLower.no_357s a b c P4 d hS h34 hSe hpos.1 hpos.2.1 hpos.2.2.1 h
  rcases good_cons hg with e | hg
  · -- r = 11
    subst e
    cases Nat.lt_or_ge P4 22 with
    | inr h22 => exact LibAOmega4r11.no_3_5_11_s a b c P4 d hS h22 hSe hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 h
    | inl h21 =>
      have hs := dispatch [12, 16, 18] 10 21 (by decide) P4 (Nat.le_of_lt_succ h21) h34 hS hSe
      rcases good_cons hs with e | hs
      · subst e; exact no_3_5_11_13 a b c d [] hp hd ho hpos h
      rcases good_cons hs with e | hs
      · subst e; exact no_3_5_11_17 a b c d [] hp hd ho hpos h
      rcases good_cons hs with e | hs
      · subst e; exact no_3_5_11_19 a b c d [] hp hd ho hpos h
      exact Bool.noConfusion hs
  rcases good_cons hg with e | hg
  · -- r = 13
    subst e
    have h16 : 16 ≤ P4 := by
      cases Nat.lt_or_ge P4 16 with
      | inr g => exact g
      | inl l =>
        have hs := dispatch [] 12 15 (by decide) P4 (Nat.le_of_lt_succ l) h34 hS hSe
        exact Bool.noConfusion hs
    exact LibAOmega4r13.no_3_5_13_s a b c P4 d hS h16 hSe hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 h
  rcases good_cons hg with e | hg
  · -- r = 17
    subst e
    cases Nat.lt_or_ge P4 256 with
    | inr g =>
      exact (LibAOddPerfect4S.four_5_17_s_le251 (2, a) (4, b) (16, c) (P4, d) [] hp hc rfl rfl rfl g trivial h).elim
    | inl l => exact LibAOmega4Fin.no_3_5_17_s a b c P4 d h34 (Nat.le_of_lt_succ l) hS hSe hpos h
  rcases good_cons hg with e | hg
  · -- r = 19
    subst e
    cases Nat.lt_or_ge P4 96 with
    | inr g =>
      exact (LibAOddPerfect4S.four_5_19_s_le89 (2, a) (4, b) (18, c) (P4, d) [] hp hc rfl rfl rfl g trivial h).elim
    | inl l => exact LibAOmega4Fin.no_3_5_19_s a b c P4 d h34 (Nat.le_of_lt_succ l) hS hSe hpos h
  rcases good_cons hg with e | hg
  · -- r = 23
    subst e
    cases Nat.lt_or_ge P4 52 with
    | inr g =>
      exact (LibAOddPerfect4S.four_5_23_s_le47 (2, a) (4, b) (22, c) (P4, d) [] hp hc rfl rfl rfl g trivial h).elim
    | inl l => exact LibAOmega4Fin.no_3_5_23_s a b c P4 d h34 (Nat.le_of_lt_succ l) hS hSe hpos h
  rcases good_cons hg with e | hg
  · -- r = 29
    subst e
    cases Nat.lt_or_ge P4 36 with
    | inr g =>
      exact (LibAOddPerfect4S.four_5_29_s_le31 (2, a) (4, b) (28, c) (P4, d) [] hp hc rfl rfl rfl g trivial h).elim
    | inl l => exact LibAOmega4Fin.no_3_5_29_s a b c P4 d h34 (Nat.le_of_lt_succ l) hS hSe hpos h
  exact Bool.noConfusion hg

def allPos : List (Nat × Nat) → Prop := allL (fun y => 1 ≤ y.2)

/-- **Sylvester: an odd perfect number has at least five distinct prime factors.** -/
theorem omega_ge5 (L : List (Nat × Nat)) (hp : primesP L) (hc : LibAOddPerfectNo3.chainP L) (ho : oddsP L)
    (hpos : posE L) (h : Perf L) : 5 ≤ L.length := by
  have h4 := LibAOddOmega4.omega_ge4 L hp hc ho h
  cases Nat.lt_or_ge L.length 5 with
  | inr g => exact g
  | inl l =>
    have e4 : L.length = 4 := Nat.le_antisymm (Nat.le_of_lt_succ l) h4
    cases L with
    | nil => exact absurd (show (0 : Nat) = 4 from e4) (by decide)
    | cons x L =>
    cases L with
    | nil => exact absurd (show (1 : Nat) = 4 from e4) (by decide)
    | cons y L =>
    cases L with
    | nil => exact absurd (show (2 : Nat) = 4 from e4) (by decide)
    | cons z L =>
    cases L with
    | nil => exact absurd (show (3 : Nat) = 4 from e4) (by decide)
    | cons w L =>
    cases L with
    | cons v L =>
      have e : L.length + 1 + 1 + 1 + 1 + 1 = 4 := e4
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e))))
    | nil =>
      exact (no_omega4 x.1 x.2 y.1 y.2 z.1 z.2 w.1 w.2 hp hc ho hpos h).elim

end LibAOmega4

#print axioms LibAOmega4.dispatch
#print axioms LibAOmega4.no_omega4
#print axioms LibAOmega4.omega_ge5

#print axioms LibAOmega4.good_cons
#print axioms LibAOmega4.not_even_odd
