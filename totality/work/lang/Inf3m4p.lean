/-
  lang/Inf3m4p — T43, cycle 532: **p ≡ 3 (mod 4), p ≡ 1 (mod ℓ^(e+1)) beyond every bound, for every prime ℓ ≡ 3 (mod 4) and every e.**

  z = (ℓO)² ≡ 1 (mod 4), y = z^(ℓ^e) ≡ 1 (mod 4), G = Φ_ℓ(y) = gN(y, ℓ) ≡ ℓ ≡ 3 (mod 4). A prime r | G has z of order ℓ^(e+1)
  in 𝔽_r (ChebPow.ordpow, r ≠ ℓ), so ℓ^(e+1) | r − 1; r ∤ z (G ≡ 1 mod y and z | y), so r is odd and > B; hasG mod 4.
    pow41, gN41, inf_3m4p
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inf3m4
import lang.ChebPow

namespace Cheb

open FTAChain ZMod TwoPrime

theorem pow41 (s : Nat) : ∀ k, ∃ t, (4 * s + 1) ^ k = 4 * t + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := pow41 s k
    exact ⟨4 * t * s + t + s, by show (4 * s + 1) ^ k * (4 * s + 1) = _; rw [ht]; lib_nat⟩

theorem gN41 (s : Nat) : ∀ n, ∃ k, gN (4 * s + 1) n = 4 * k + n
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨k, hk⟩ := gN41 s n
    obtain ⟨t, ht⟩ := pow41 s n
    exact ⟨k + t, by show gN (4 * s + 1) n + (4 * s + 1) ^ n = _; rw [hk, ht]; lib_nat⟩

theorem inf_3m4p (c e B : Nat) (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1) :
    ∃ p, (∀ d, Dv d p → d = 1 ∨ d = p) ∧ B < p ∧ (∃ k, p = 4 * k + 3) ∧
      ∃ q, p = q * (2 * (2 * c) + 1 + 1 + 1) ^ (e + 1) + 1 := by
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + 1)
  -- u = ℓ·O odd, z = u², y = z^(ℓ^e)
  have hu : (2 * (2 * c) + 1 + 1 + 1) * Two2.ofac (B + 1) = 2 * ((2 * (2 * c) + 1 + 1 + 1) * a + 2 * c + 1) + 1 := by rw [ha]; lib_nat
  generalize hU : (2 * (2 * c) + 1 + 1 + 1) * Two2.ofac (B + 1) = u at hu
  generalize hv : (2 * (2 * c) + 1 + 1 + 1) * a + 2 * c + 1 = v at hu
  have hz : u * u = 4 * (v * v + v) + 1 := by rw [hu]; lib_nat
  obtain ⟨t, ht⟩ := pow41 (v * v + v) ((2 * (2 * c) + 1 + 1 + 1) ^ e)
  rw [← hz] at ht
  generalize hY : (u * u) ^ ((2 * (2 * c) + 1 + 1 + 1) ^ e) = y at ht
  obtain ⟨k0, hk0⟩ := gN41 t (2 * (2 * c) + 1 + 1 + 1)
  rw [← ht] at hk0
  have hE : 1 ≤ (2 * (2 * c) + 1 + 1 + 1) ^ e := pow_pos' _ (Nat.le_add_left 1 _) e
  obtain ⟨E, hE'⟩ := le_dest2 1 _ hE
  have huy : Dv u y := ⟨(u * u) ^ E * u, by rw [← hY, ← hE']; show (u * u) ^ E * (u * u) = _; lib_nat⟩
  have hlu : Dv (2 * (2 * c) + 1 + 1 + 1) u := ⟨Two2.ofac (B + 1), by rw [← hU]; lib_nat⟩
  have hG1 : gN y (2 * (2 * c) + 1 + 1 + 1) = 1 + y * gN y (2 * (2 * c) + 1 + 1) := by
    show gN y ((2 * (2 * c) + 1 + 1) + 1) = _
    rw [Nat.add_comm _ 1, gN_one]
  have hcop : ∀ l, Dv (l + 1 + 1) (gN y (2 * (2 * c) + 1 + 1 + 1)) → Dv (l + 1 + 1) u → False := fun l h1 h2 => by
    rw [hG1] at h1
    exact dv_one_absurd l (dv_sub (l + 1) (y * gN y (2 * (2 * c) + 1 + 1)) 1
      (dv_trans _ _ _ (dv_trans _ _ _ h2 huy) ⟨gN y (2 * (2 * c) + 1 + 1), Nat.mul_comm _ _⟩)
      (by rw [Nat.add_comm (y * gN y (2 * (2 * c) + 1 + 1)) 1]; exact h1))
  have hGodd : ∀ r, gN y (2 * (2 * c) + 1 + 1 + 1) = r * 2 → False := fun r hr => by
    rw [hk0] at hr
    exact InfSplit.odd_not_dv2 (2 * k0 + 2 * c + 1) r (by rw [← hr]; lib_nat)
  have hall : ∀ l, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) → Dv (l + 1 + 1) (gN y (2 * (2 * c) + 1 + 1 + 1)) →
      (∃ a, l + 1 + 1 = a * (1 + 3) + 1) ∨ (∃ a, l + 1 + 1 = a * (1 + 3) + (1 + 2)) := by
    intro l hq hdv
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      rw [h2] at hdv; obtain ⟨r, hr⟩ := hdv; exact hGodd r hr
    · rcases EveryPrime.nat_even_odd m with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨i, by rw [hm, hi]; lib_nat⟩
      · exact Or.inl ⟨i + 1, by rw [hm, hi]; lib_nat⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqG⟩ := hasG 1 _ hall _ _ (Nat.le_refl _) (dv_refl _) ⟨k0 + c, by rw [hk0]; lib_nat⟩
  have hq2 : 2 ≤ q := by rw [hb]; exact Nat.le_add_left _ _
  obtain ⟨q', hq'⟩ := le_dest2 2 q hq2
  rw [← hq'] at hq hqG hb
  have hq'' : ∀ d, Dv d (q' + 1 + 1) → d = 1 ∨ d = q' + 1 + 1 := hq
  have hqu : Dv (q' + 1 + 1) u → False := hcop q' hqG
  refine ⟨q' + 2, hq, ?_, ⟨b, by show q' + 1 + 1 = _; rw [hb]; lib_nat⟩, ?_⟩
  · cases Nat.lt_or_ge B (q' + 2) with
    | inl h => exact h
    | inr h =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · obtain ⟨r, hr⟩ := dv_trans 2 (q' + 1 + 1) _ ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ hqG
        exact hGodd r hr
      · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        have hB : 2 * i + 1 ≤ B := by rw [hi] at h; exact h
        have hqO := Two2.dv_ofac (B + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        apply hqu
        show Dv (q' + 2) u
        rw [hi, ← hU]
        exact dv_trans _ _ _ hqO ⟨2 * (2 * c) + 1 + 1 + 1, by lib_nat⟩
  · rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      obtain ⟨r, hr⟩ := dv_trans 2 (q' + 1 + 1) _ ⟨i + 1, by rw [hi]; lib_nat⟩ hqG
      exact hGodd r hr
    · subst hm
      have hz0 : emb (ring (2 * m + 1 + 1)) (u * u) ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => by
        have := dv_of_emb _ _ e0
        rcases euclid_core (2 * m + 1) (2 * v) u hq'' (by rw [← hu]; exact this) with h | h
        · exact hqu (by rw [hu]; exact h)
        · exact hqu h
      have hg : geo (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) (u * u)) ((2 * (2 * c) + 1 + 1 + 1) ^ e))
          (2 * (2 * c) + 1 + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
        rw [← Cyclo2l.emb_pow, hY, ← emb_gN]; exact emb_dv _ _ hqG
      rcases ordpow (ring (2 * m + 1 + 1)) (2 * (2 * c) + 1) hl e _ _ hg (Cyclo2l.ferm1 m hq'' _ hz0) with ⟨r, hr⟩ | h
      · exact ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩
      · exfalso
        rw [geo_one_emb] at h
        rcases hl _ (dv_of_emb _ _ h) with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · exact hqu (by rw [e]; exact hlu)

end Cheb

#print axioms Cheb.pow41
#print axioms Cheb.gN41
#print axioms Cheb.inf_3m4p
