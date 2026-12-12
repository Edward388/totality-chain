/-
  lang/Inf2m3 — T43, cycle 540: **p ≡ 2 (mod 3), p ≡ 1 (mod ℓ^(e+1)) beyond every bound, for every prime ℓ ≡ 5 (mod 6) and every e.**

  (ℤ/3)^× has two elements, so a value ≡ 2 (mod 3) has a prime factor ≡ 2 (mod 3). O = 3^v·O′ (Val.split), u = 2ℓO′ (3 ∤ u),
  z = u² ≡ 1 (mod 3), y = z^(ℓ^e) ≡ 1 (mod 3), G = Φ_ℓ(y) ≡ ℓ ≡ 2 (mod 3). Prime factors r of G: r ∤ u, so r ≠ 2, r > B unless r = 3,
  and r ≠ 3 since 3 ∤ G; ChebPow.ordpow gives ℓ^(e+1) | r − 1. ChebPowInf.hasG (modulus 3).
    pow31, gN31, sq31, inf_2m3
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inf3m4p
import lang.Val
import lang.PhiPow
import lang.StrongMult1

namespace Cheb

open FTAChain ZMod TwoPrime

theorem pow31 (s : Nat) : ∀ k, ∃ t, (3 * s + 1) ^ k = 3 * t + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := pow31 s k
    exact ⟨3 * t * s + t + s, by show (3 * s + 1) ^ k * (3 * s + 1) = _; rw [ht]; lib_nat⟩

theorem gN31 (s : Nat) : ∀ n, ∃ k, gN (3 * s + 1) n = 3 * k + n
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨k, hk⟩ := gN31 s n
    obtain ⟨t, ht⟩ := pow31 s n
    exact ⟨k + t, by show gN (3 * s + 1) n + (3 * s + 1) ^ n = _; rw [hk, ht]; lib_nat⟩

theorem sq31 (u : Nat) (h3 : Dv 3 u → False) : ∃ s, u * u = 3 * s + 1 := by
  obtain ⟨t, ρ, ht, hρ⟩ := Order.divmod 2 u
  match ρ, hρ with
  | 0, _ => exact absurd ⟨t, by rw [ht]; lib_nat⟩ h3
  | 1, _ => exact ⟨3 * t * t + 2 * t, by rw [ht]; lib_nat⟩
  | 2, _ => exact ⟨3 * t * t + 4 * t + 1, by rw [ht]; lib_nat⟩
  | ρ + 3, hρ => exact absurd hρ (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 ρ) h))

theorem inf_2m3 (c e B : Nat) (hl : ∀ d, Dv d (2 * (3 * c + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * c + 1) + 1 + 1 + 1)) :
    ∃ p, (∀ d, Dv d p → d = 1 ∨ d = p) ∧ B < p ∧ (∃ k, p = 3 * k + 2) ∧ ∃ q, p = q * (2 * (3 * c + 1) + 1 + 1 + 1) ^ (e + 1) + 1 := by
  have h3p : ∀ d, Dv d (1 + 1 + 1) → d = 1 ∨ d = 1 + 1 + 1 := StrongMult1.three_prime
  -- O = 3^v · O′
  have hO1 : 1 ≤ Two2.ofac (B + 1) := by obtain ⟨a, ha⟩ := Two2.ofac_odd (B + 1); rw [ha]; exact Nat.le_add_left 1 _
  obtain ⟨v, O', hvO, hO'⟩ := Val.split 1 _ _ (Nat.le_refl _) hO1
  have h32 : Dv (1 + 1 + 1) 2 → False := fun h => by
    obtain ⟨k, hk⟩ := dv_le _ 1 h
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj ((show k + 1 + 1 + 1 = 1 + 1 + 1 + k by lib_nat).trans hk)))
  have h3l : Dv (1 + 1 + 1) (2 * (3 * c + 1) + 1 + 1 + 1) → False := fun h => by
    obtain ⟨k, hk⟩ := h
    exact Nat.noConfusion ((Inf3mod8.uniq_rem 2 k (2 * c + 1) 0 2 (Nat.zero_lt_succ 2) (Nat.lt_succ_self 2)
      ((show k * (2 + 1) + 0 = k * (1 + 1 + 1) by lib_nat).trans (hk.symm.trans (by lib_nat)))))
  generalize hu : 2 * (2 * (3 * c + 1) + 1 + 1 + 1) * O' = u
  have h3u : Dv (1 + 1 + 1) u → False := by
    rw [← hu]; exact Val.ndv_mul 1 _ O' h3p (Val.ndv_mul 1 2 _ h3p h32 h3l) hO'
  obtain ⟨s0, hs0⟩ := sq31 u h3u
  obtain ⟨t, ht⟩ := pow31 s0 ((2 * (3 * c + 1) + 1 + 1 + 1) ^ e)
  rw [← hs0] at ht
  generalize hY : (u * u) ^ ((2 * (3 * c + 1) + 1 + 1 + 1) ^ e) = y at ht
  obtain ⟨k0, hk0⟩ := gN31 t (2 * (3 * c + 1) + 1 + 1 + 1)
  rw [← ht] at hk0
  have hE : 1 ≤ (2 * (3 * c + 1) + 1 + 1 + 1) ^ e := pow_pos' _ (Nat.le_add_left 1 _) e
  obtain ⟨E, hE'⟩ := le_dest2 1 _ hE
  have huy : Dv u y := ⟨(u * u) ^ E * u, by rw [← hY, ← hE']; show (u * u) ^ E * (u * u) = _; lib_nat⟩
  have hlu : Dv (2 * (3 * c + 1) + 1 + 1 + 1) u := ⟨2 * O', by rw [← hu]; lib_nat⟩
  have h2u : Dv 2 u := ⟨(2 * (3 * c + 1) + 1 + 1 + 1) * O', by rw [← hu]; lib_nat⟩
  have hG1 : gN y (2 * (3 * c + 1) + 1 + 1 + 1) = 1 + y * gN y (2 * (3 * c + 1) + 1 + 1) := by
    show gN y ((2 * (3 * c + 1) + 1 + 1) + 1) = _
    rw [Nat.add_comm _ 1, gN_one]
  have hcop : ∀ l, Dv (l + 1 + 1) (gN y (2 * (3 * c + 1) + 1 + 1 + 1)) → Dv (l + 1 + 1) u → False := fun l h1 h2 => by
    rw [hG1] at h1
    exact dv_one_absurd l (dv_sub (l + 1) (y * gN y (2 * (3 * c + 1) + 1 + 1)) 1
      (dv_trans _ _ _ (dv_trans _ _ _ h2 huy) ⟨gN y (2 * (3 * c + 1) + 1 + 1), Nat.mul_comm _ _⟩)
      (by rw [Nat.add_comm (y * gN y (2 * (3 * c + 1) + 1 + 1)) 1]; exact h1))
  have hG2 : gN y (2 * (3 * c + 1) + 1 + 1 + 1) = (k0 + 2 * c + 1) * 3 + 2 := by rw [hk0]; lib_nat
  have hG3 : Dv (1 + 1 + 1) (gN y (2 * (3 * c + 1) + 1 + 1 + 1)) → False := fun h => by
    obtain ⟨k, hk⟩ := h
    exact Nat.noConfusion (Inf3mod8.uniq_rem 2 k (k0 + 2 * c + 1) 0 2 (Nat.zero_lt_succ 2) (Nat.lt_succ_self 2)
      ((show k * (2 + 1) + 0 = k * (1 + 1 + 1) by lib_nat).trans (hk.symm.trans (by rw [hG2]))))
  have hall : ∀ l, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) → Dv (l + 1 + 1) (gN y (2 * (3 * c + 1) + 1 + 1 + 1)) →
      (∃ a, l + 1 + 1 = a * (0 + 3) + 1) ∨ (∃ a, l + 1 + 1 = a * (0 + 3) + (0 + 2)) := by
    intro l hq hdv
    obtain ⟨a, ρ, ha, hρ⟩ := Order.divmod 2 (l + 1 + 1)
    match ρ, hρ, ha with
    | 0, _, ha =>
      exfalso
      rcases hq 3 ⟨a, by rw [ha]; lib_nat⟩ with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact hG3 (by rw [show 1 + 1 + 1 = l + 1 + 1 from e]; exact hdv)
    | 1, _, ha => exact Or.inl ⟨a, by rw [ha]⟩
    | 2, _, ha => exact Or.inr ⟨a, by rw [ha]⟩
    | ρ + 3, hρ, _ => exact absurd hρ (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 ρ) h))
  obtain ⟨q, hq, ⟨b, hb⟩, hqG⟩ := hasG 0 _ hall _ _ (Nat.le_refl _) (dv_refl _) ⟨k0 + 2 * c + 1, by rw [hG2]⟩
  have hq2 : 2 ≤ q := by rw [hb]; exact Nat.le_add_left _ _
  obtain ⟨q', hq'⟩ := le_dest2 2 q hq2
  rw [← hq'] at hq hqG hb
  have hq'' : ∀ d, Dv d (q' + 1 + 1) → d = 1 ∨ d = q' + 1 + 1 := hq
  have hqu : Dv (q' + 1 + 1) u → False := hcop q' hqG
  have hodd : ∀ i, q' + 1 + 1 = 2 * i → False := fun i hi => by
    rcases hq'' 2 ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ with e | e
    · exact Nat.noConfusion (Nat.succ.inj e)
    · exact hqu (by rw [← e]; exact h2u)
  refine ⟨q' + 2, hq, ?_, ⟨b, by show q' + 1 + 1 = _; rw [hb]; lib_nat⟩, ?_⟩
  · cases Nat.lt_or_ge B (q' + 2) with
    | inl h => exact h
    | inr h =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact hodd i hi
      · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        have hB : 2 * i + 1 ≤ B := by rw [hi] at h; exact h
        have hqO := Two2.dv_ofac (B + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        rw [← hi, hvO] at hqO
        have hP : 1 ≤ (1 + 1 + 1) ^ v := pow_pos' _ (Nat.le_add_left 1 _) v
        obtain ⟨P, hP'⟩ := le_dest2 1 _ hP
        rw [← hP'] at hqO
        rcases euclid_core q' P O' hq'' hqO with e | e
        · rw [hP'] at e
          have e' := PhiSq.dv_pow_prime q' _ hq'' (Nat.le_add_left 1 _) v e
          rcases h3p _ e' with e2 | e2
          · exact Nat.noConfusion (Nat.succ.inj e2)
          · rw [e2] at hb
            exact Nat.noConfusion (Inf3mod8.uniq_rem 2 1 b 0 2 (Nat.zero_lt_succ 2) (Nat.lt_succ_self 2) (by rw [← hb]))
        · exact hqu (by rw [← hu]; exact dv_mul_left _ _ _ e)
  · rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m, hm⟩
    · exact absurd (show q' + 1 + 1 = 2 * (i + 1) by rw [hi]; lib_nat) (hodd (i + 1))
    · subst hm
      have hz0 : emb (ring (2 * m + 1 + 1)) (u * u) ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => by
        have h1 := dv_of_emb _ _ e0
        match u, h3u, hqu, h1 with
        | 0, h3u, _, _ => exact h3u ⟨0, rfl⟩
        | u' + 1, _, hqu, h1 =>
          rcases euclid_core (2 * m + 1) u' (u' + 1) hq'' h1 with h | h
          · exact hqu h
          · exact hqu h
      have hg : geo (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) (u * u)) ((2 * (3 * c + 1) + 1 + 1 + 1) ^ e))
          (2 * (3 * c + 1) + 1 + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
        rw [← Cyclo2l.emb_pow, hY, ← emb_gN]; exact emb_dv _ _ hqG
      rcases ordpow (ring (2 * m + 1 + 1)) (2 * (3 * c + 1) + 1) hl e _ _ hg (Cyclo2l.ferm1 m hq'' _ hz0) with ⟨r, hr⟩ | h
      · exact ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩
      · exfalso
        rw [geo_one_emb] at h
        rcases hl _ (dv_of_emb _ _ h) with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · exact hqu (by rw [e]; exact hlu)

end Cheb

#print axioms Cheb.pow31
#print axioms Cheb.gN31
#print axioms Cheb.sq31
#print axioms Cheb.inf_2m3
