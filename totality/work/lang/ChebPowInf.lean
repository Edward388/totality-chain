/-
  lang/ChebPowInf — T43, cycle 411: **p ≡ −1 (mod ℓ^(e+1)) for every prime ℓ ≢ 1 (mod 8) and every e.**

  ℓ = 2d + 3, M = ℓ^e (odd), F = f_{d+1} ∘ C_M (the minimal polynomial of 2cos(2π/ℓ^(e+1))), L = ℓ^(e+1), n = L·(B + 2)! = t + 2.
  C_M(n) = c = t' + 2 ∈ ℕ (c_ge), C_M(−x) = −C_M(x) and C_M(0) = 0 (M odd), so N₀ = F(n) = N⁺(t', d+1) or −F(−n) = N⁻(t', ·) as in
  ChebInf, with F(0) = f_{d+1}(0) = ∓1 and n | N₀ + 1. Prime factors of N₀ are ≡ ±1 (mod L) (ChebRootPow.rootp) and ≠ ℓ.
    c_ge, pow_odd, C_neg_odd, Cz_odd       ℕ-facts and odd M
    hasG                                   descent for an abstract modulus L = K' + 3 and an abstract "allowed" hypothesis
    inf_pow                                ∀ B ∃ prime p > B, ℓ^(e+1) | p + 1
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ChebRootPow
import lang.ChebAll

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map InfSplit

theorem c_ge (t : Nat) : ∀ k, ∃ t', (cd t k).1 = t' + 2
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨t', ht'⟩ := c_ge t k
    exact ⟨t' + (cd t k).2, by show (cd t k).1 + (cd t k).2 = _; rw [ht']; lib_nat⟩

theorem pow_odd (d : Nat) : ∀ e, ∃ a, (2 * d + 1 + 1 + 1) ^ e = 2 * a + 1
  | 0 => ⟨0, rfl⟩
  | e + 1 => by
    obtain ⟨a, ha⟩ := pow_odd d e
    exact ⟨2 * a * d + 3 * a + d + 1, by show (2 * d + 1 + 1 + 1) ^ e * (2 * d + 1 + 1 + 1) = _; rw [ha]; lib_nat⟩

theorem C_neg_odd {R : Type} (K : DetChain.CRing R) (s : R) (a : Nat) : C K (K.neg s) (2 * a + 1) = K.neg (C K s (2 * a + 1)) := by
  rw [(C_neg2 K s (2 * a + 1)).1, pw_m1]; lib_ring

theorem Cz_odd {R : Type} (K : DetChain.CRing R) : ∀ a, C K K.zero (2 * a + 1) = K.zero
  | 0 => rfl
  | a + 1 => by
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 2 by lib_nat, Cz2, Cz_odd K a]; lib_ring

/-- Descent modulo L = K' + 3 for an abstract N₀ whose prime factors are ≡ ±1 (mod L). -/
theorem hasG (K' N0 : Nat)
    (hall : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) N0 →
      (∃ a, l + 1 + 1 = a * (K' + 3) + 1) ∨ (∃ a, l + 1 + 1 = a * (K' + 3) + (K' + 2))) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * (K' + 3) + (K' + 2)) →
    ∃ q, (∀ e, Dv e q → e = 1 ∨ e = q) ∧ (∃ b, q = b * (K' + 3) + (K' + 2)) ∧ Dv q N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * (K' + 3) + K') with
    | ⟨l, hl', hmin⟩ =>
    have hq := lp_prime _ l hl' hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl'
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases hall l hq hlN0 with ⟨b, hb⟩ | ⟨b, hb⟩
    · match hlN with
      | ⟨N', hN'⟩ =>
      match cofactorC (K' + 2) b N' a (by rw [← hb, ← ha, hN']; lib_nat) with
      | ⟨c, hc⟩ =>
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      match hasG K' N0 hall G N' hlt hN'0 ⟨c, hc⟩ with
      | ⟨q, hq', hqL, hqN⟩ => exact ⟨q, hq', hqL, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩

/-- **Dirichlet for p ≡ −1 (mod ℓ^(e+1)), ℓ = 2d + 3 prime, d + 1 ≢ 0 (mod 4).** -/
theorem inf_pow (d e : Nat) (hl : ∀ k, Dv k (2 * d + 1 + 1 + 1) → k = 1 ∨ k = 2 * d + 1 + 1 + 1)
    (hd : ∃ i, d + 1 = 4 * i + 1 ∨ d + 1 = 4 * i + 2 ∨ d + 1 = 4 * i + 3) (B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ Dv ((2 * d + 1 + 1 + 1) ^ (e + 1)) (p + 1) := by
  -- L = ℓ^(e+1) = K' + 3
  have hL3 : 3 ≤ (2 * d + 1 + 1 + 1) ^ (e + 1) :=
    Nat.le_trans (Nat.le_add_left 3 (2 * d)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul (pow_pos' _ (Nat.le_add_left 1 _) e) (Nat.le_refl _)))
  obtain ⟨K', hK'⟩ := le_dest2 _ _ hL3
  obtain ⟨f, hf⟩ := fac_pos (B + 2)
  have hge : 2 ≤ (K' + 3) * (f + 1) := Nat.le_trans (Nat.le_add_left 2 (K' + 1)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_le_mul (Nat.le_refl _) (Nat.le_add_left 1 f)))
  obtain ⟨t, ht⟩ := le_dest2 _ _ hge
  have hn2 : Dv 2 (t + 2) := by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 B)
    exact ⟨(K' + 3) * r, by rw [ht, ← hf, hr]; lib_nat⟩
  have hnB : ∀ q, 1 ≤ q → q ≤ B → Dv q (t + 2) := fun q h1 h2 => by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) q h1 (Nat.le_trans h2 (Nat.le_add_right B 2))
    exact ⟨(K' + 3) * r, by rw [ht, ← hf, hr]; lib_nat⟩
  have hLn : Dv (K' + 3) (t + 2) := ⟨f + 1, by rw [ht]; lib_nat⟩
  have hln : Dv (2 * d + 1 + 1 + 1) (t + 2) := dv_trans _ _ _ ⟨(2 * d + 1 + 1 + 1) ^ e, by
    rw [hK']; rfl⟩ hLn
  obtain ⟨a, ha⟩ := pow_odd d e
  obtain ⟨t', ht'⟩ := c_ge t ((2 * d + 1 + 1 + 1) ^ e)
  -- the value N₀ and its root, in both sign cases
  have hcase : ∃ N0, Dv (t + 2) (N0 + 1) ∧ ∀ m, Dv (2 * m + 1 + 1 + 1) N0 →
      ∃ x : Zp (2 * m + 1 + 1), fd (ring (2 * m + 1 + 1)) (C (ring (2 * m + 1 + 1)) x ((2 * d + 1 + 1 + 1) ^ e)) (d + 1) = (ring (2 * m + 1 + 1)).zero := by
    obtain ⟨i, hi⟩ := hd
    rcases hi with h1 | h23
    · refine ⟨Nneg t' (2 * i), ?_, fun m hq => ⟨(ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) (t + 2)), ?_⟩⟩
      · apply dv_of_emb
        have h := fd_neg (ring (t + 1)) t' (2 * i)
        rw [← ht', ← C_emb, emb_self, ha, Cz_odd, show (ring (t + 1)).neg (ring (t + 1)).zero = (ring (t + 1)).zero by lib_ring,
          show 2 * (2 * i) + 1 = 4 * i + 1 by lib_nat, fz_per, fz1] at h
        show (ring (t + 1)).add (emb (ring (t + 1)) (Nneg t' (2 * i))) (ring (t + 1)).one = _
        rw [h]; lib_ring
      · rw [ha, C_neg_odd, ← ha, C_emb, ht', h1, show 4 * i + 1 = 2 * (2 * i) + 1 by lib_nat, fd_neg, emb_dv _ _ hq]
        lib_ring
    · refine ⟨Npos t' (d + 1), ?_, fun m hq => ⟨emb (ring (2 * m + 1 + 1)) (t + 2), ?_⟩⟩
      · apply dv_of_emb
        have h := fd_pos (ring (t + 1)) t' (d + 1)
        rw [← ht', ← C_emb, emb_self, ha, Cz_odd] at h
        have hfz : fd (ring (t + 1)) (ring (t + 1)).zero (d + 1) = (ring (t + 1)).neg (ring (t + 1)).one := by
          rcases h23 with h2 | h3
          · rw [h2, fz_per, fz2]
          · rw [h3, fz_per, fz3]
        rw [hfz] at h
        show (ring (t + 1)).add (emb (ring (t + 1)) (Npos t' (d + 1))) (ring (t + 1)).one = _
        rw [← h]; lib_ring
      · rw [C_emb, ht', fd_pos, emb_dv _ _ hq]
  obtain ⟨N0, hcong, hrt⟩ := hcase
  have hodd : ∀ r, N0 ≠ r * 2 := fun r hr =>
    dv_one_absurd 0 (dv_sub 1 N0 1 ⟨r, hr⟩ (dv_trans _ _ _ hn2 hcong))
  have hall : ∀ l, (∀ k, Dv k (l + 1 + 1) → k = 1 ∨ k = l + 1 + 1) → Dv (l + 1 + 1) N0 →
      (∃ b, l + 1 + 1 = b * (K' + 3) + 1) ∨ (∃ b, l + 1 + 1 = b * (K' + 3) + (K' + 2)) := by
    intro l hq hdv
    rcases EveryPrime.nat_even_odd l with ⟨j, hj⟩ | ⟨m, hm⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hq 2 ⟨j + 1, by rw [hj]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      rw [h2] at hdv
      obtain ⟨r, hr⟩ := hdv
      exact hodd r hr
    · subst hm
      obtain ⟨x, hx⟩ := hrt m hdv
      rcases rootp m hq (2 * d + 1) (d + 1) e hl (by lib_nat) (Fp2Sqrt.two_ne m) x hx with ⟨b, hb⟩ | ⟨b, hb⟩ | h3
      · exact Or.inl ⟨b, by rw [← hK'] at hb; rw [← hb]⟩
      · rw [← hK'] at hb
        match b, hb with
        | 0, hb => exact absurd (hb.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
        | b + 1, hb => exact Or.inr ⟨b, Nat.succ.inj (by
            show 2 * m + 1 + 1 + 1 + 1 = b * (K' + 3) + (K' + 2) + 1
            rw [hb, Nat.succ_mul]; rfl)⟩
      · exfalso
        rw [geo_one_emb] at h3
        have hdl := dv_of_emb (2 * m + 1 + 1) _ h3
        cases hl _ hdl with
        | inl e => exact Nat.noConfusion (Nat.succ.inj e)
        | inr e =>
          rw [e] at hdv
          exact dv_one_absurd (2 * d + 1) (dv_sub (2 * d + 1 + 1) N0 1 hdv (dv_trans _ _ _ hln hcong))
  obtain ⟨c, hc⟩ := dv_trans _ _ _ hLn hcong
  have hc0 : ∃ c, N0 = c * (K' + 3) + (K' + 2) := by
    match c, hc with
    | 0, hc => exact absurd (hc.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
    | c + 1, hc => exact ⟨c, Nat.succ.inj (by show N0 + 1 = c * (K' + 3) + (K' + 2) + 1; rw [hc, Nat.succ_mul]; rfl)⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := hasG K' N0 hall N0 N0 (Nat.le_refl _) (dv_refl _) hc0
  refine ⟨q, hq, ?_, ⟨b + 1, by rw [← hK', hb]; lib_nat⟩⟩
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    have hqn := hnB q (by rw [hb]; exact Nat.le_add_left 1 _) h
    have hq1 : q = (b * (K' + 3) + (K' + 1)) + 1 := hb
    have h1 := dv_trans _ _ _ hqn hcong
    rw [hq1] at hqN h1
    exact dv_one_absurd (b * (K' + 3) + K') (dv_sub _ N0 1 hqN h1)

end Cheb

#print axioms Cheb.c_ge
#print axioms Cheb.pow_odd
#print axioms Cheb.C_neg_odd
#print axioms Cheb.Cz_odd
#print axioms Cheb.hasG
#print axioms Cheb.inf_pow
