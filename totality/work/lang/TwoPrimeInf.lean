/-
  lang/TwoPrimeInf — T43, cycle 419: **p ≡ 1 (mod ℓ₁^(a+1)) and p ≡ 1 (mod ℓ₂^(b+1)) beyond every bound**, ℓ₁, ℓ₂ any primes.

  x = ℓ₁ℓ₂·(B + 2)!, y = x^(ℓ₁^a ℓ₂^b), A = Φ_{ℓ₁}(y^{ℓ₂}), C = Φ_{ℓ₂}(y^{ℓ₁}), D = Φ_{ℓ₁}(y), B' = Φ_{ℓ₂}(y) (as geometric sums).
  A·B' = gN(y, ℓ₁ℓ₂) = D·C and A > D, so (TwoPrime.copr_div) some prime r divides both A and C. A ≡ 1 (mod x), so r ∤ x, r > B.
  In 𝔽_r: Φ_{ℓ₁}((x^(ℓ₂^(b+1)))^(ℓ₁^a)) = 0 gives ℓ₁^(a+1) | r − 1, and symmetrically ℓ₂^(b+1) | r − 1 (ChebPow.ordpow).
    pow_mono, gN_gt, gN_one, inf_two
  With Cyclo2l (2^a ℓ^b) this gives p ≡ 1 modulo any modulus with at most two prime factors, without Φ_N.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwoPrime

namespace TwoPrime

open FTAChain ZMod YMChain ConicSum G4Gen G4Map InfSplit Cheb

theorem pow_mono (y δ : Nat) : ∀ n, ∃ e, (y + δ) ^ n = y ^ n + e
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨e, he⟩ := pow_mono y δ n
    exact ⟨e * y + (y ^ n + e) * δ, by show (y + δ) ^ n * (y + δ) = y ^ n * y + _; rw [he]; generalize y ^ n = U; lib_nat⟩

theorem gN_gt (y δ : Nat) : ∀ k, ∃ e, gN (y + δ) (k + 1 + 1) = gN y (k + 1 + 1) + δ + e
  | 0 => ⟨0, by show 0 + (y + δ) ^ 0 + (y + δ) ^ 1 = 0 + y ^ 0 + y ^ 1 + δ + 0; show 0 + 1 + 1 * (y + δ) = 0 + 1 + 1 * y + δ + 0; lib_nat⟩
  | k + 1 => by
    obtain ⟨e, he⟩ := gN_gt y δ k
    obtain ⟨e', he'⟩ := pow_mono y δ (k + 1 + 1)
    exact ⟨e + e', by show gN (y + δ) (k + 1 + 1) + (y + δ) ^ (k + 1 + 1) = gN y (k + 1 + 1) + y ^ (k + 1 + 1) + δ + (e + e'); rw [he, he']; lib_nat⟩

theorem gN_one (w : Nat) (p : Nat) : gN w (1 + p) = 1 + w * gN w p := by
  rw [gN_add]; show 0 + 1 + w ^ 1 * gN w p = _; rw [show w ^ 1 = 1 * w from rfl, Nat.one_mul]

/-- A·B = D·C, D ≥ 1: either a prime divides both A and C, or A | D (constructive, deciding divisibility at each prime). -/
theorem common_or_dv (C B : Nat) : ∀ G A D, A ≤ G → 1 ≤ A → 1 ≤ D → A * B = D * C →
    (∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv (l + 1 + 1) A ∧ Dv (l + 1 + 1) C) ∨ Dv A D
  | 0, _, _, hAG, hA1, _, _ => absurd (Nat.le_trans hA1 hAG) (Nat.not_succ_le_zero 0)
  | G + 1, A, D, hAG, hA1, hD1, hABDC => by
    obtain ⟨A', hA'⟩ := le_dest2 1 A hA1
    match A', hA' with
    | 0, hA' => exact Or.inr ⟨D, by rw [← hA']; lib_nat⟩
    | n + 1, hA' =>
      obtain ⟨l, hl, hmin⟩ := lp_exists n
      have hpr := lp_prime _ l hl hmin
      have hlA : Dv (l + 1 + 1) A := by rw [← hA']; show Dv (l + 1 + 1) (n + 1 + 1); exact hl
      rcases dv_dec (l + 1) C with hC | hC
      · exact Or.inl ⟨l, hpr, hlA, hC⟩
      · obtain ⟨D', hD'⟩ := le_dest2 1 D hD1
        have hDC : Dv (l + 1 + 1) ((D' + 1) * C) := by
          obtain ⟨s, hs⟩ := hlA
          exact ⟨s * B, by rw [hD', ← hABDC, hs]; lib_nat⟩
        rcases euclid_core (l) D' C hpr hDC with hD | hC'
        · obtain ⟨A2, hA2⟩ := hlA
          obtain ⟨D2, hD2⟩ := hD
          rw [hD'] at hD2
          have hcan : A2 * B = D2 * C := by
            apply mul_cancel (l + 1)
            calc (l + 1 + 1) * (A2 * B) = A * B := by rw [hA2]; lib_nat
              _ = D * C := hABDC
              _ = _ := by rw [hD2]; lib_nat
          have hA2pos : 1 ≤ A2 := by
            match A2, hA2 with
            | 0, hA2 => exact absurd (hA2.trans (Nat.zero_mul _)) (fun h => by rw [← hA'] at h; exact Nat.noConfusion h)
            | k + 1, _ => exact Nat.le_add_left 1 k
          have hD2pos : 1 ≤ D2 := by
            match D2, hD2 with
            | 0, hD2 => rw [hD2, Nat.zero_mul] at hD1; exact absurd hD1 (Nat.not_succ_le_zero 0)
            | k + 1, _ => exact Nat.le_add_left 1 k
          have hlt : A2 ≤ G := by
            have e : A = A2 + A2 * (l + 1) := by rw [hA2]; lib_nat
            have h1' : 1 ≤ A2 * (l + 1) := Nat.mul_le_mul hA2pos (Nat.le_add_left 1 l)
            exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' A2) (by rw [← e]; exact hAG))
          rcases common_or_dv C B G A2 D2 hlt hA2pos hD2pos hcan with ⟨l', hp', h1, h2⟩ | ⟨r, hr⟩
          · exact Or.inl ⟨l', hp', dv_trans _ _ _ h1 ⟨l + 1 + 1, by rw [hA2]; lib_nat⟩, h2⟩
          · exact Or.inr ⟨r, by rw [hD2, hA2, hr]; lib_nat⟩
        · exact absurd hC' hC

/-- **Primes ≡ 1 modulo ℓ₁^(a+1) and ℓ₂^(b+1) beyond every bound.** -/
theorem inf_two (j1 j2 a b B : Nat) (hl1 : ∀ k, Dv k (j1 + 1 + 1) → k = 1 ∨ k = j1 + 1 + 1)
    (hl2 : ∀ k, Dv k (j2 + 1 + 1) → k = 1 ∨ k = j2 + 1 + 1) :
    ∃ p, (∀ k, Dv k (p + 1) → k = 1 ∨ k = p + 1) ∧ B < p + 1 ∧ Dv ((j1 + 1 + 1) ^ (a + 1)) p ∧ Dv ((j2 + 1 + 1) ^ (b + 1)) p := by
  obtain ⟨f, hf⟩ := fac_pos (B + 2)
  have hx2 : Dv 2 ((j1 + 1 + 1) * (j2 + 1 + 1) * (f + 1)) := by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 B)
    exact ⟨(j1 + 1 + 1) * (j2 + 1 + 1) * r, by rw [← hf, hr]; lib_nat⟩
  have hx1 : Dv (j1 + 1 + 1) ((j1 + 1 + 1) * (j2 + 1 + 1) * (f + 1)) := ⟨(j2 + 1 + 1) * (f + 1), by lib_nat⟩
  have hxl2 : Dv (j2 + 1 + 1) ((j1 + 1 + 1) * (j2 + 1 + 1) * (f + 1)) := ⟨(j1 + 1 + 1) * (f + 1), by lib_nat⟩
  have hxB : ∀ q, 1 ≤ q → q ≤ B + 2 → Dv q ((j1 + 1 + 1) * (j2 + 1 + 1) * (f + 1)) := fun q h1 h2 => by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) q h1 h2
    exact ⟨(j1 + 1 + 1) * (j2 + 1 + 1) * r, by rw [← hf, hr]; lib_nat⟩
  generalize hxdef : (j1 + 1 + 1) * (j2 + 1 + 1) * (f + 1) = x at hx2 hx1 hxl2 hxB
  have hx4 : 2 ≤ x := by
    rw [← hxdef]; exact Nat.le_trans (Nat.le_add_left 2 j1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) (Nat.le_add_left 1 (j2 + 1))))
        (Nat.le_add_left 1 f)))
  have hE : 1 ≤ (j1 + 1 + 1) ^ a * (j2 + 1 + 1) ^ b :=
    Nat.mul_le_mul (Cheb.pow_pos' _ (Nat.le_add_left 1 _) a) (Cheb.pow_pos' _ (Nat.le_add_left 1 _) b)
  obtain ⟨E', hE'⟩ := le_dest2 _ _ hE
  have hxy : Dv x (x ^ ((j1 + 1 + 1) ^ a * (j2 + 1 + 1) ^ b)) := by rw [← hE']; exact ⟨x ^ E', rfl⟩
  have hy2 : 2 ≤ x ^ ((j1 + 1 + 1) ^ a * (j2 + 1 + 1) ^ b) := by
    rw [← hE']; exact Nat.le_trans hx4 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm)
      (Nat.mul_le_mul (Cheb.pow_pos' x (Nat.le_trans (Nat.le_add_left 1 1) hx4) E') (Nat.le_refl x)))
  generalize hydef : x ^ ((j1 + 1 + 1) ^ a * (j2 + 1 + 1) ^ b) = y at hxy hy2
  -- A·B' = D·C
  have hABDC : gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) * gN y (j2 + 1 + 1) = gN y (j1 + 1 + 1) * gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1) := by
    calc _ = gN y (j2 + 1 + 1) * gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) := Nat.mul_comm _ _
      _ = gN y ((j2 + 1 + 1) * (j1 + 1 + 1)) := (gN_split y _ _).symm
      _ = gN y ((j1 + 1 + 1) * (j2 + 1 + 1)) := by rw [Nat.mul_comm (j2 + 1 + 1) (j1 + 1 + 1)]
      _ = _ := gN_split y _ _
  -- A ≡ 1 (mod x)
  have hA1 : ∃ K, gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) = 1 + K * x := by
    obtain ⟨s, hs⟩ := hxy
    refine ⟨y ^ (j2 + 1) * s * gN (y ^ (j2 + 1 + 1)) (j1 + 1), ?_⟩
    rw [show j1 + 1 + 1 = 1 + (j1 + 1) by lib_nat, gN_one]
    show 1 + y ^ (j2 + 1) * y * gN (y ^ (j2 + 1 + 1)) (j1 + 1) = _
    rw [hs]; generalize y ^ (j2 + 1) = U; generalize gN (y ^ (j2 + 1 + 1)) (j1 + 1) = V; lib_nat
  obtain ⟨K, hK⟩ := hA1
  have hcop : ∀ q', Dv (q' + 1 + 1) (gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1)) → Dv (q' + 1 + 1) x → False := fun q' h1 h2 => by
    obtain ⟨s, hs⟩ := h2
    rw [hK] at h1
    exact dv_one_absurd q' (dv_sub (q' + 1) (K * x) 1 ⟨K * s, by rw [hs]; lib_nat⟩ (by rw [Nat.add_comm (K * x) 1]; exact h1))
  -- a common prime of A and C
  obtain ⟨y0, hy0⟩ := le_dest2 2 y hy2
  have hD1 : 1 ≤ gN y (j1 + 1 + 1) := by
    rw [show j1 + 1 + 1 = 1 + (j1 + 1) by lib_nat, gN_one]; exact Nat.le_add_right 1 _
  obtain ⟨e1, he1⟩ := le_dest2 1 (y ^ j2) (Cheb.pow_pos' y (Nat.le_trans (Nat.le_add_left 1 1) hy2) j2)
  have hyl : y ^ (j2 + 1 + 1) = y + ((e1 * y * y) + y * (y0 + 1)) := by
    show y ^ j2 * y * y = _; rw [← he1]; rw [← hy0]; lib_nat
  obtain ⟨g, hg⟩ := gN_gt y ((e1 * y * y) + y * (y0 + 1)) j1
  rw [← hyl] at hg
  have hcommon : ∃ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) ∧ Dv (l + 1 + 1) (gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1)) ∧
      Dv (l + 1 + 1) (gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1)) := by
    rcases common_or_dv _ _ _ _ _ (Nat.le_refl _) (Nat.le_trans hD1 (by rw [hg]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hD1 hABDC with h | ⟨k, hk⟩
    · exact h
    · exfalso
      match k, hk with
      | 0, hk => rw [hk, Nat.zero_mul] at hD1; exact absurd hD1 (Nat.not_succ_le_zero 0)
      | k + 1, hk =>
        have h1 : gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) ≤ gN y (j1 + 1 + 1) := by
          rw [hk]; exact Nat.le_trans (Nat.le_add_left _ (k * _)) (Nat.le_of_eq (Nat.succ_mul k _).symm)
        rw [hg] at h1
        have h2 : 1 ≤ (e1 * y * y) + y * (y0 + 1) := by
          rw [← hy0]; exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul (Nat.le_add_left 1 (y0 + 1)) (Nat.le_add_left 1 y0))) (Nat.le_add_left _ _)
        exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.le_trans (Nat.le_add_right _ g) h1))
  obtain ⟨l, hq, hlA, hlC⟩ := hcommon
  rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hlA
    exact hcop 0 hlA hx2
  · subst hm
    have hX0 : emb (ring (2 * m + 1 + 1)) x ≠ (ring (2 * m + 1 + 1)).zero := fun e => hcop (2 * m + 1) hlA (dv_of_emb _ _ e)
    have hXq := Cyclo2l.ferm1 m hq _ hX0
    have hpowz : ∀ n, Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) n) (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := fun n => by
      rw [TwoPower.pwpow, Nat.mul_comm n (2 * m + 1 + 1), ← TwoPower.pwpow, hXq, TwoPower.pwone]
    have hembA : emb (ring (2 * m + 1 + 1)) (y ^ (j2 + 1 + 1)) = Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) ((j2 + 1 + 1) ^ (b + 1))) ((j1 + 1 + 1) ^ a) := by
      rw [← hydef, Cyclo2l.emb_pow, Cyclo2l.emb_pow, TwoPower.pwpow, TwoPower.pwpow]
      congr 1
      show (j1 + 1 + 1) ^ a * (j2 + 1 + 1) ^ b * (j2 + 1 + 1) = (j2 + 1 + 1) ^ b * (j2 + 1 + 1) * (j1 + 1 + 1) ^ a
      generalize (j1 + 1 + 1) ^ a = P; generalize (j2 + 1 + 1) ^ b = Q; lib_nat
    have hembC : emb (ring (2 * m + 1 + 1)) (y ^ (j1 + 1 + 1)) = Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) ((j1 + 1 + 1) ^ (a + 1))) ((j2 + 1 + 1) ^ b) := by
      rw [← hydef, Cyclo2l.emb_pow, Cyclo2l.emb_pow, TwoPower.pwpow, TwoPower.pwpow]
      congr 1
      show (j1 + 1 + 1) ^ a * (j2 + 1 + 1) ^ b * (j1 + 1 + 1) = (j1 + 1 + 1) ^ a * (j1 + 1 + 1) * (j2 + 1 + 1) ^ b
      generalize (j1 + 1 + 1) ^ a = P; generalize (j2 + 1 + 1) ^ b = Q; lib_nat
    have hgA : geo (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) ((j2 + 1 + 1) ^ (b + 1))) ((j1 + 1 + 1) ^ a)) (j1 + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
      rw [← hembA, ← emb_gN]; exact emb_dv _ _ hlA
    have hgC : geo (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) ((j1 + 1 + 1) ^ (a + 1))) ((j2 + 1 + 1) ^ b)) (j2 + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
      rw [← hembC, ← emb_gN]; exact emb_dv _ _ hlC
    have hpart1 : Dv ((j1 + 1 + 1) ^ (a + 1)) (2 * m + 1 + 1) := by
      rcases ordpow (ring (2 * m + 1 + 1)) j1 hl1 a _ _ hgA (hpowz _) with h | h
      · exact h
      · exfalso
        rw [geo_one_emb] at h
        cases hl1 _ (dv_of_emb _ _ h) with
        | inl e => exact Nat.noConfusion (Nat.succ.inj e)
        | inr e => rw [e] at hlA; exact hcop j1 hlA hx1
    have hpart2 : Dv ((j2 + 1 + 1) ^ (b + 1)) (2 * m + 1 + 1) := by
      rcases ordpow (ring (2 * m + 1 + 1)) j2 hl2 b _ _ hgC (hpowz _) with h | h
      · exact h
      · exfalso
        rw [geo_one_emb] at h
        cases hl2 _ (dv_of_emb _ _ h) with
        | inl e => exact Nat.noConfusion (Nat.succ.inj e)
        | inr e =>
          rw [e] at hlA
          exact hcop j2 hlA hxl2
    refine ⟨2 * m + 1 + 1, hq, ?_, hpart1, hpart2⟩
    cases Nat.lt_or_ge B (2 * m + 1 + 1 + 1) with
    | inl h => exact h
    | inr h => exact absurd (hxB _ (Nat.le_add_left 1 _) (Nat.le_trans h (Nat.le_add_right B 2))) (fun hd => hcop (2 * m + 1) hlA hd)

end TwoPrime

#print axioms TwoPrime.pow_mono
#print axioms TwoPrime.gN_gt
#print axioms TwoPrime.gN_one
#print axioms TwoPrime.common_or_dv
#print axioms TwoPrime.inf_two
