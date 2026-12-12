/-
  lang/Inf5m8 — T43, cycle 537: **p ≡ 5 (mod 8), p ≡ 1 (mod 4n) beyond every bound, for every odd squarefree n ≥ 3.**

  x = 2nO (O odd factorial up to B + c), y = x² ≡ 4 (mod 8). PhiSq8.sqfree8 for the primes of 2n (2 prepended) gives F with
  Inv(2n, y, F), y^φ ≤ cF and F ≡ 5 (mod 8). A prime r | F has ord_r y = 2n, hence ord_r x = 4n (OrdQ.ord_of_pow with q = 2;
  ord x = 2n would give y^n = 1), so 4n | r − 1 and r ≡ 1 or 5 (mod 8); r ∤ y, so r > B. Two2.hasGc (modulus 8) picks r ≡ 5.
    no_half, inf_5m8
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.PhiSq8
import lang.InfSq3
import lang.Inf2em1a
import lang.StrongMult1

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv

/-- 2n | n is impossible for n ≥ 1. -/
theorem no_half (n : Nat) (hn : 1 ≤ n) (h : Dv (n * 2) n) : False := by
  obtain ⟨c, hc⟩ := h
  match c, hc with
  | 0, hc => rw [Nat.zero_mul] at hc; rw [hc] at hn; exact Nat.not_succ_le_zero 0 hn
  | c + 1, hc =>
    have h1 : n + 1 ≤ n := Nat.le_trans (Nat.add_le_add_left hn n) (Nat.le_trans (Nat.le_of_eq (by lib_nat))
      (Nat.le_trans (Nat.le_add_left (n * 2) (c * (n * 2))) (Nat.le_of_eq ((Nat.succ_mul c (n * 2)).symm.trans hc.symm))))
    exact Nat.not_succ_le_self n h1

theorem inf_5m8 (j : Nat) (L : List Nat) (hG : Good (j :: L)) (h0 : ∃ h, pr (j :: L) = 2 * h + 1) (B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ (∃ k, p = 8 * k + 5) ∧ ∃ s, p = s * (pr (j :: L) * 2 * 2) + 1 := by
  obtain ⟨h, hh⟩ := h0
  have hG2 : Good (0 :: j :: L) := ⟨StrongMult1.two_prime, fun hd => by
    obtain ⟨c, hc⟩ := hd; rw [hh] at hc; exact InfSplit.odd_not_dv2 h c hc, hG⟩
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + cs (j :: L) + 1)
  have hOge := ofac_ge (B + cs (j :: L))
  have hu : pr (j :: L) * Two2.ofac (B + cs (j :: L) + 1) = 2 * (2 * h * a + h + a) + 1 := by rw [hh, ha]; lib_nat
  generalize hU : pr (j :: L) * Two2.ofac (B + cs (j :: L) + 1) = u at hu
  generalize hv : 2 * h * a + h + a = v at hu
  generalize hy : (2 * u) * (2 * u) = y
  have hy8 : y = 8 * (2 * v * v + 2 * v) + 4 := by rw [← hy, hu]; lib_nat
  have hxA : AllDv (j :: L) (2 * u) := by
    rw [← hU]; exact allDv_mul 2 _ _ (by rw [Nat.mul_comm]; exact allDv_mul _ _ _ (allDv_pr (j :: L)))
  have hA : AllDv (0 :: j :: L) y := ⟨⟨2 * u * u, by rw [← hy]; lib_nat⟩, by rw [← hy]; exact allDv_mul _ _ _ hxA⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Nat.le_add_left 1 _
  have hcy : cs (j :: L) + 2 ≤ y := by
    have h1 : 1 ≤ pr (j :: L) := pr_pos _
    have e1 : cs (j :: L) + 2 ≤ 2 * (B + cs (j :: L) + 1) :=
      Nat.le_trans (Nat.le_add_left (cs (j :: L) + 2) (2 * B + cs (j :: L))) (Nat.le_of_eq (by lib_nat))
    have e2 : 2 * (B + cs (j :: L) + 1) ≤ 2 * u := Nat.mul_le_mul_left 2 (by
      rw [← hU]; exact Nat.le_trans hOge (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1)))
    have e3 : 2 * u ≤ y := by
      have h2u : 1 ≤ 2 * u := Nat.le_trans hu1 (Nat.le_trans (Nat.le_add_left u u) (Nat.le_of_eq (by lib_nat)))
      rw [← hy]; exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h2u)
    exact Nat.le_trans e1 (Nat.le_trans e2 e3)
  obtain ⟨y', hy'⟩ := le_dest2 2 y (Nat.le_trans (Nat.le_add_left 2 _) hcy)
  rw [← hy'] at hA
  obtain ⟨F, I, l, _, hR⟩ := sqfree8 0 (j :: L) hG2 y' hA
  rw [show y' + 1 + 1 = y from hy'] at I l hR
  obtain ⟨f, hf⟩ := hR.1 _ hy8
  have hy1 : 1 ≤ y := Nat.le_trans (Nat.le_add_left 1 _) hcy
  have hC : cs (j :: L) < y ^ ph 0 (j :: L) :=
    Nat.le_trans (Nat.le_add_right (cs (j :: L) + 1) 1) (Nat.le_trans hcy (pow_ge y hy1 _ (ph_pos 0 (j :: L))))
  have hF2 := PhiSize.two_le _ _ _ l hC
  have hn1 : 1 ≤ pr (j :: L) := pr_pos _
  -- facts about a prime factor of F
  have hfac : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) F →
      (Dv (l + 1 + 1) y → False) ∧ ∃ s, l + 1 + 1 = s * (pr (j :: L) * 2 * 2) + 1 := by
    intro l hq hdv
    obtain ⟨hO, hg⟩ := (I l 0 hq).1 (dv_pow1 _ _ hdv)
    have hpr2 : pr (0 :: j :: L) = pr (j :: L) * 2 := rfl
    rw [hpr2] at hO hg
    obtain ⟨n', hn'⟩ := le_dest2 1 (pr (j :: L) * 2) (Nat.le_trans hn1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 1))))
    have hqy : Dv (l + 1 + 1) y → False := fun hd => by
      have hg1 : Dv (l + 1 + 1) (gN y (pr (j :: L) * 2)) := dv_base _ 0 _ hg
      rw [← hn', Nat.add_comm n' 1, gN_one] at hg1
      exact dv_one_absurd l (dv_sub (l + 1) (y * gN y n') 1 (dv_trans _ _ _ hd ⟨gN y n', Nat.mul_comm _ _⟩)
        (by rw [Nat.add_comm (y * gN y n') 1]; exact hg1))
    refine ⟨hqy, ?_⟩
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      rcases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact hqy (by rw [← e, ← hy]; exact ⟨2 * u * u, by lib_nat⟩)
    · subst hm
      have hey : emb (ring (2 * m + 1 + 1)) y = Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) (2 * u)) (0 + 1 + 1) := by
        rw [← hy, emb_mul]; show _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one _) _; lib_ring
      rw [hey] at hO
      rcases OrdQ.ord_of_pow (ring (2 * m + 1 + 1)) _ _ 0 hO (Nat.le_trans hn1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 1)))) StrongMult1.two_prime with h1 | h1
      · exfalso
        have hyn : Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) (2 * u)) (0 + 1 + 1)) (pr (j :: L)) = (ring (2 * m + 1 + 1)).one := by
          rw [OrdQ.pw_pw, Nat.mul_comm (0 + 1 + 1) (pr (j :: L))]; exact h1.1
        exact no_half _ hn1 (hO.2 _ hyn)
      · have hX0 : emb (ring (2 * m + 1 + 1)) (2 * u) ≠ (ring (2 * m + 1 + 1)).zero := fun e0 =>
          hqy (dv_trans _ _ _ (dv_of_emb _ _ e0) ⟨2 * u, hy.symm⟩)
        obtain ⟨r, hr⟩ := h1.2 _ (Cyclo2l.ferm1 m hq _ hX0)
        exact ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩
  have hall : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) F →
      (∃ a, l + 1 + 1 = a * (7 + 1) + 1) ∨ (∃ a, l + 1 + 1 = a * (7 + 1) + (3 + 2)) := by
    intro l hq hdv
    obtain ⟨_, s0, hs0⟩ := hfac l hq hdv
    rw [hs0, hh]
    rcases EveryPrime.nat_even_odd s0 with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨t * (2 * h + 1), by rw [ht]; lib_nat⟩
    · exact Or.inr ⟨t * (2 * h + 1) + h, by rw [ht]; lib_nat⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqF⟩ := Two2.hasGc 7 3 F (Nat.succ_le_succ (Nat.le_add_left 5 2)) hall F F (Nat.le_refl _) (dv_refl _) ⟨f, by rw [hf]; lib_nat⟩
  have hq2 : 2 ≤ q := by rw [hb]; exact Nat.le_trans (Nat.le_add_left 2 3) (Nat.le_add_left _ _)
  obtain ⟨q', hq'⟩ := le_dest2 2 q hq2
  rw [← hq'] at hq hqF hb
  have hq'' : ∀ e, Dv e (q' + 1 + 1) → e = 1 ∨ e = q' + 1 + 1 := hq
  obtain ⟨hqy, s, hs⟩ := hfac q' hq'' hqF
  refine ⟨q' + 2, hq, ?_, ⟨b, by show q' + 1 + 1 = _; rw [hb]; lib_nat⟩, ⟨s, hs⟩⟩
  cases Nat.lt_or_ge B (q' + 2) with
  | inl hlt => exact hlt
  | inr hge =>
    exfalso
    rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
    · rcases hq'' 2 ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact hqy (by rw [← e, ← hy]; exact ⟨2 * u * u, by lib_nat⟩)
    · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
      have hB : 2 * i + 1 ≤ B + cs (j :: L) := by rw [hi] at hge; exact Nat.le_trans hge (Nat.le_add_right B _)
      have hqO := Two2.dv_ofac (B + cs (j :: L) + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
      apply hqy
      show Dv (q' + 2) y
      rw [hi, ← hy, ← hU]
      exact dv_trans _ _ _ hqO ⟨2 * (2 * (pr (j :: L) * Two2.ofac (B + cs (j :: L) + 1))) * pr (j :: L), by lib_nat⟩

end PhiSq

#print axioms PhiSq.no_half
#print axioms PhiSq.inf_5m8
