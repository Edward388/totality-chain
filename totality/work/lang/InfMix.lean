/-
  lang/InfMix — T43, cycle 530: **for every prime ℓ ≡ 3 (mod 4) there are primes p ≡ 1 (mod 4), p ≡ −1 (mod ℓ) beyond every bound**
  (the class a ≡ 1 mod 4, a ≡ −1 mod ℓ of (ℤ/4ℓ)^×; a² ≡ 1).

  O = odd factorial up to B, O = ℓ^v·w (Val.split), t = 2w, m with (m² + 1)^d = −1 (LucNonRes), x = 2 + t(m + i),
  F = |ψ_ℓ(x)|² = N ∈ ℕ (LucModQ.natF). Then N ≡ −1 (mod ℓ) (LucModL.modl); no q | t divides N (LucModQ.modq); a prime r ≡ 3 (mod 4)
  does not divide N (LucMixT.no_r3_t); a prime r ≡ 1 (mod 4) dividing N is ≡ ±1 (mod ℓ) (LucMixT.k2_t). The descent
  ChebPowInf.hasG gives a prime factor ≡ −1 (mod ℓ); it is ≡ 1 (mod 4) and does not divide O, so it exceeds B.
    eq_l, cls_m1, inf_mix
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.LucModQ
import lang.ChebPowInf
import lang.Two2Inf
import lang.PhiPow
import lang.LucMul

namespace Cheb

open FTAChain ZMod LibRing LibInt

/-- A prime dividing ℓ² is ℓ. -/
theorem eq_l (l L : Nat) (hr : ∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1)
    (hL : ∀ e, Dv e (L + 1 + 1) → e = 1 ∨ e = L + 1 + 1) (h : Dv (l + 1 + 1) ((L + 1 + 1) * (L + 1 + 1))) : l + 1 + 1 = L + 1 + 1 := by
  have h' : Dv (l + 1 + 1) (L + 1 + 1) := by
    rcases euclid_core l (L + 1) (L + 1 + 1) hr h with e | e
    · exact e
    · exact e
  rcases hL _ h' with e | e
  · exact absurd (Nat.succ.inj e) (fun h => Nat.noConfusion h)
  · exact e

/-- emb N = −1 in ℤ/ℓ gives N = qℓ + (ℓ − 1). -/
theorem cls_m1 (M N : Nat) (h : emb (ring (M + 1)) N = (ring (M + 1)).neg (ring (M + 1)).one) :
    ∃ q, N = q * (M + 1 + 1) + (M + 1) := by
  obtain ⟨q, ρ, hq, hρ⟩ := Order.divmod (M + 1) N
  have he : emb (ring (M + 1)) N = mk (M + 1) ρ := by
    rw [hq, emb_add, emb_mul, emb_self, ← emb_mk]
    show (ring (M + 1)).add ((ring (M + 1)).mul _ (ring (M + 1)).zero) _ = _
    lib_ring
  rw [he] at h
  have hval : (mk (M + 1) ρ).val = ρ := md_small _ ρ hρ
  have h1 : ρ = M + 1 := by
    rw [← hval, h]
    show md (M + 1) ((M + 1) * md (M + 1) 1) = _
    rw [md_small _ 1 (Nat.succ_le_succ (Nat.le_add_left 1 _)), Nat.mul_one]
    exact md_small _ _ (Nat.lt_succ_self _)
  exact ⟨q, by rw [hq, h1]⟩

theorem inf_mix (c B : Nat) (hl : ∀ e, Dv e (2 * (2 * c) + 1 + 1 + 1) → e = 1 ∨ e = 2 * (2 * c) + 1 + 1 + 1) :
    ∃ p, (∀ e, Dv e p → e = 1 ∨ e = p) ∧ B < p ∧ (∃ k, p = 4 * k + 1) ∧ Dv (2 * (2 * c) + 1 + 1 + 1) (p + 1) := by
  obtain ⟨m, hm⟩ := nonres c hl
  -- O = ℓ^v · w, t = 2w
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + 1)
  have hO1 : 1 ≤ Two2.ofac (B + 1) := by rw [ha]; exact Nat.le_add_left 1 _
  obtain ⟨v, w, hvw, hw⟩ := Val.split (2 * (2 * c) + 1) _ _ (Nat.le_refl _) hO1
  have hl2 : Dv (2 * (2 * c) + 1 + 1 + 1) 2 → False := fun h => by
    obtain ⟨k, hk⟩ := dv_le _ 1 h
    have e : 2 * (2 * c) + k + 1 + 1 + 1 = 0 + 1 + 1 := (by lib_nat : 2 * (2 * c) + k + 1 + 1 + 1 = 2 * (2 * c) + 1 + 1 + 1 + k).trans hk
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))
  have hlt : Dv (2 * (2 * c) + 1 + 1 + 1) (2 * w) → False := Val.ndv_mul _ 2 w hl hl2 hw
  generalize ht : 2 * w = t at hlt
  -- N
  obtain ⟨N, hN⟩ := natF (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) (2 * c + 1)).1
    (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) (2 * c + 1)).2
  have hNl := modl c m t N hl hm hlt hN
  have hlN : Dv (2 * (2 * c) + 1 + 1 + 1) N → False := fun h => by
    rw [emb_dv _ _ h] at hNl
    exact Fp2Sqrt.two_ne (2 * c) (by
      calc (ring (2 * (2 * c) + 1 + 1)).add (ring (2 * (2 * c) + 1 + 1)).one (ring (2 * (2 * c) + 1 + 1)).one
          = (ring (2 * (2 * c) + 1 + 1)).add ((ring (2 * (2 * c) + 1 + 1)).neg ((ring (2 * (2 * c) + 1 + 1)).neg (ring (2 * (2 * c) + 1 + 1)).one))
              ((ring (2 * (2 * c) + 1 + 1)).neg ((ring (2 * (2 * c) + 1 + 1)).neg (ring (2 * (2 * c) + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * (2 * c) + 1 + 1)).add ((ring (2 * (2 * c) + 1 + 1)).neg (ring (2 * (2 * c) + 1 + 1)).zero) ((ring (2 * (2 * c) + 1 + 1)).neg (ring (2 * (2 * c) + 1 + 1)).zero) := by rw [← hNl]
        _ = _ := by lib_ring)
  -- a prime dividing t and N is ℓ, impossible
  have hqtN : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) t → Dv (l + 1 + 1) N → False := fun l hr h1 h2 => by
    have hq := modq (l + 1) m t (2 * c + 1) N h1 hN
    rw [emb_dv _ _ h2] at hq
    have h3 := dv_of_emb (l + 1) _ hq.symm
    have e := eq_l l (2 * (2 * c) + 1) hr hl (by rw [show 2 * (2 * c + 1) + 1 = 2 * (2 * c) + 1 + 1 + 1 by lib_nat] at h3; exact h3)
    rw [e] at h2; exact hlN h2
  have h2t : Dv 2 t := ⟨w, by rw [← ht]; lib_nat⟩
  have hall : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) N →
      (∃ a, l + 1 + 1 = a * (2 * (2 * c) + 3) + 1) ∨ (∃ a, l + 1 + 1 = a * (2 * (2 * c) + 3) + (2 * (2 * c) + 2)) := by
    intro l hr hdv
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m', hm'⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hr 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      exact hqtN l hr (by rw [h2]; exact h2t) hdv
    · subst hm'
      have hlr : Dv (2 * (2 * c) + 1 + 1 + 1) (2 * m' + 1 + 1 + 1) → False := fun h => by
        rcases hr _ h with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · rw [← e] at hdv; exact hlN hdv
      have hrt : Dv (2 * m' + 1 + 1 + 1) t → False := fun h => hqtN (2 * m' + 1) hr h hdv
      rcases EveryPrime.nat_even_odd m' with ⟨e, he⟩ | ⟨e, he⟩
      · exfalso
        subst he
        exact no_r3_t e c (2 + m * t) t N hr hl hlr hrt hN hdv
      · rcases k2_t m' (2 + m * t) t (2 * c + 1) N (2 * (2 * c) + 1) hr ⟨e + 1, by rw [he]; lib_nat⟩ hl (by lib_nat) hN hdv with h | h | h
        · obtain ⟨b, hb⟩ := h
          exact Or.inl ⟨b, by rw [hb]⟩
        · obtain ⟨b, hb⟩ := h
          match b, hb with
          | 0, hb => exact absurd (hb.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
          | b + 1, hb => exact Or.inr ⟨b, add_rc 1 _ _ (hb.trans (by lib_nat))⟩
        · exfalso
          rw [geo_one_emb] at h
          rcases hl _ (dv_of_emb _ _ h) with e | e
          · exact Nat.noConfusion (Nat.succ.inj e)
          · exact hlr ⟨1, by rw [e]; lib_nat⟩
  obtain ⟨q0, hq0⟩ := cls_m1 (2 * (2 * c) + 1) N hNl
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := hasG (2 * (2 * c)) N hall N N (Nat.le_refl _) (dv_refl _) ⟨q0, by rw [hq0]⟩
  have hq2 : 2 ≤ q := by rw [hb]; exact Nat.le_trans (Nat.le_add_left 2 (2 * (2 * c))) (Nat.le_add_left _ _)
  obtain ⟨q', hq'⟩ := le_dest2 2 q hq2
  rw [← hq'] at hq hqN hb
  have hq'' : ∀ e, Dv e (q' + 1 + 1) → e = 1 ∨ e = q' + 1 + 1 := hq
  have hqt : Dv (q' + 1 + 1) t → False := fun h => hqtN q' hq'' h hqN
  have hql : Dv (2 * (2 * c) + 1 + 1 + 1) (q' + 1 + 1) → False := fun h => by
    rcases hq'' _ h with e | e
    · exact Nat.noConfusion (Nat.succ.inj e)
    · rw [← e] at hqN; exact hlN hqN
  refine ⟨q' + 2, hq, ?_, ?_, ⟨b + 1, by show q' + 1 + 1 + 1 = _; rw [hb]; lib_nat⟩⟩
  · -- q > B
    cases Nat.lt_or_ge B (q' + 2) with
    | inl h => exact h
    | inr h =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · rcases hq'' 2 ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · exact hqt (by rw [← e]; exact h2t)
      · have hqO : Dv (q' + 1 + 1) (Two2.ofac (B + 1)) := by
          have hB : 2 * i + 1 ≤ B := by rw [hi] at h; exact h
          have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
          show Dv (q' + 2) _
          rw [hi]; exact Two2.dv_ofac (B + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        rw [hvw] at hqO
        have hP : 1 ≤ (2 * (2 * c) + 1 + 1 + 1) ^ v := pow_pos' _ (Nat.le_add_left 1 _) v
        obtain ⟨P, hP'⟩ := le_dest2 1 _ hP
        rw [← hP'] at hqO
        rcases euclid_core q' P w hq'' hqO with e | e
        · rw [hP'] at e
          have e' := PhiSq.dv_pow_prime q' _ hq'' (Nat.le_add_left 1 _) v e
          have e2 := eq_l q' (2 * (2 * c) + 1) hq'' hl (dv_trans _ _ _ e' ⟨2 * (2 * c) + 1 + 1 + 1, rfl⟩)
          rw [e2] at hqN; exact hlN hqN
        · exact hqt (by rw [← ht]; exact dv_mul_left 2 _ _ e)
  · -- q ≡ 1 (mod 4)
    rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m', hm'⟩
    · exfalso
      rcases hq'' 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact hqt (by rw [← e]; exact h2t)
    · subst hm'
      rcases EveryPrime.nat_even_odd m' with ⟨e, he⟩ | ⟨e, he⟩
      · exfalso
        subst he
        exact no_r3_t e c (2 + m * t) t N hq'' hl hql hqt hN hqN
      · refine ⟨e + 1, ?_⟩
        rw [he]
        lib_nat

end Cheb

#print axioms Cheb.eq_l
#print axioms Cheb.cls_m1
#print axioms Cheb.inf_mix
