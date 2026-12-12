/-
  lang/Two2Inf — T43, cycle 415: **p ≡ −1 (mod 2^e) for every e** (Euclid with v_{k+1} = v_k² − 2).

  n = 3·O² (O = 1·3·5·…·(2B + 1)), so n ≡ 3 (mod 4) and every odd q ≤ B divides n. N₀ = v_k(n), k = j + 1:
    v + 1 = (u + 1)(u + 3) for v = u² + 4u + 2 = (u + 2)² − 2, so 2^(k+2) | N₀ + 1 (doubling from n + 1 ≡ 0 mod 4);
    v_k(0) = ±2, so N₀ ≡ ±2 (mod n) and no odd q ≤ B divides N₀;
    every prime factor of N₀ is odd with a root of v_k, hence ≡ ±1 (mod 2^(k+2)) (Two2Root.root2q); ChebPowInf.hasG.
    uv, it_emb, uv_mod, itz, ofac, ofac_odd, dv_ofac, inf_2pow
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Two2Root
import lang.ChebPowInf

namespace Two2

open FTAChain ZMod YMChain ConicSum G4Gen G4Map InfSplit Cheb

def uv (u0 : Nat) : Nat → Nat
  | 0 => u0
  | k + 1 => uv u0 k * uv u0 k + (uv u0 k + uv u0 k + uv u0 k + uv u0 k)

theorem it_emb {R : Type} (K : DetChain.CRing R) (u0 : Nat) : ∀ k, it K (emb K (u0 + 2)) k = emb K (uv u0 k + 2)
  | 0 => rfl
  | k + 1 => by
    show K.add (K.mul (it K (emb K (u0 + 2)) k) (it K (emb K (u0 + 2)) k)) (K.neg (K.add K.one K.one)) =
      emb K (uv u0 k * uv u0 k + (uv u0 k + uv u0 k + uv u0 k + uv u0 k) + 2)
    rw [it_emb K u0 k]
    generalize uv u0 k = u
    rw [emb_add K (u * u + (u + u + u + u)) 2, emb_add K (u * u) (u + u + u + u), emb_mul K u u, emb_add K (u + u + u) u,
      emb_add K (u + u) u, emb_add K u u, emb_add K u 2]
    generalize emb K u = a
    show K.add (K.mul (K.add a (K.add (K.add K.zero K.one) K.one)) (K.add a (K.add (K.add K.zero K.one) K.one))) (K.neg (K.add K.one K.one)) =
      K.add (K.add (K.mul a a) (K.add (K.add (K.add a a) a) a)) (K.add (K.add K.zero K.one) K.one)
    lib_ring

theorem uv_mod (u0 : Nat) (h0 : ∃ r, u0 + 3 = r * 4) : ∀ k, ∃ r, uv u0 k + 3 = r * 2 ^ (k + 2)
  | 0 => h0
  | k + 1 => by
    obtain ⟨r, hr⟩ := uv_mod u0 h0 k
    show ∃ r, uv u0 k * uv u0 k + (uv u0 k + uv u0 k + uv u0 k + uv u0 k) + 3 = r * (2 ^ (k + 2) * 2)
    generalize uv u0 k = u at hr
    rcases EveryPrime.nat_even_odd u with ⟨s, hs⟩ | ⟨s, hs⟩
    · exfalso
      rw [hs] at hr
      exact odd_not_dv2 (s + 1) (r * 2 ^ (k + 1)) (by
        rw [show r * 2 ^ (k + 1) * 2 = r * (2 ^ (k + 1) * 2) by lib_nat]
        show 2 * (s + 1) + 1 = r * 2 ^ (k + 2); rw [← hr]; lib_nat)
    · refine ⟨(s + 1) * r, ?_⟩
      rw [hs] at hr ⊢
      generalize 2 ^ (k + 2) = X at hr ⊢
      calc _ = (2 * s + 2) * (2 * s + 1 + 3) := by lib_nat
        _ = (2 * s + 2) * (r * X) := by rw [hr]
        _ = _ := by lib_nat

theorem itz {R : Type} (K : DetChain.CRing R) : ∀ j,
    it K K.zero (j + 1) = K.neg (K.add K.one K.one) ∨ it K K.zero (j + 1) = K.add K.one K.one
  | 0 => Or.inl (by show K.add (K.mul K.zero K.zero) (K.neg (K.add K.one K.one)) = _; lib_ring)
  | j + 1 => by
    have e : it K K.zero (j + 1 + 1) = K.add (K.mul (it K K.zero (j + 1)) (it K K.zero (j + 1))) (K.neg (K.add K.one K.one)) := rfl
    rw [e]
    rcases itz K j with h | h
    · exact Or.inr (by rw [h]; lib_ring)
    · exact Or.inr (by rw [h]; lib_ring)

def ofac : Nat → Nat
  | 0 => 1
  | k + 1 => ofac k * (2 * k + 1)

theorem ofac_odd : ∀ k, ∃ a, ofac k = 2 * a + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨a, ha⟩ := ofac_odd k
    exact ⟨2 * a * k + a + k, by show ofac k * (2 * k + 1) = _; rw [ha]; lib_nat⟩

theorem dv_ofac : ∀ B i, i + 1 ≤ B → Dv (2 * i + 1) (ofac B)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | B + 1, i, h => by
    cases Nat.lt_or_ge i B with
    | inl hl =>
      obtain ⟨r, hr⟩ := dv_ofac B i hl
      exact ⟨r * (2 * B + 1), by show ofac B * (2 * B + 1) = _; rw [hr]; lib_nat⟩
    | inr hg =>
      have e : i = B := Nat.le_antisymm (Nat.le_of_succ_le_succ h) hg
      subst e
      exact ⟨ofac i, rfl⟩

/-- **Dirichlet for p ≡ −1 (mod 2^(j+3)), every j.** -/
theorem inf_2pow (j B : Nat) : ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ Dv (2 ^ (j + 3)) (p + 1) := by
  have hL3 : 3 ≤ 2 ^ (j + 3) := Nat.le_trans (Nat.le_add_left 3 5)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Cheb.pow_pos' 2 (Nat.le_add_left 1 1) j) (Nat.le_refl 2)) (Nat.le_refl 2)) (Nat.le_refl 2))
  obtain ⟨K', hK'⟩ := le_dest2 _ _ hL3
  obtain ⟨a, ha⟩ := ofac_odd (B + 1)
  -- n = 3·O², O = ofac (B + 1) = 2a + 1
  have hge : 2 ≤ 3 * (ofac (B + 1) * ofac (B + 1)) := by
    rw [ha]; exact Nat.le_trans (Nat.le_add_left 2 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 3).symm)
      (Nat.mul_le_mul (Nat.le_refl 3) (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))))
  obtain ⟨t, ht⟩ := le_dest2 _ _ hge
  have h4 : ∃ r, t + 3 = r * 4 := ⟨3 * (a * a + a) + 1, by
    have e : t + 2 = 3 * ((2 * a + 1) * (2 * a + 1)) := by rw [ht, ha]
    calc t + 3 = (t + 2) + 1 := rfl
      _ = _ := by rw [e]; lib_nat⟩
  obtain ⟨r0, hr0⟩ := uv_mod t h4 (j + 1)
  -- N₀ = v_{j+1}(n) = uv t (j+1) + 2
  have hcong : Dv (K' + 3) (uv t (j + 1) + 2 + 1) := ⟨r0, by rw [hK']; exact hr0⟩
  have hodd : ∀ r, uv t (j + 1) + 2 ≠ r * 2 := fun r hr => by
    obtain ⟨c, hc⟩ := hcong
    rw [hr] at hc
    exact odd_not_dv2 r (c * (2 ^ (j + 2))) (by
      rw [show c * 2 ^ (j + 2) * 2 = c * (2 ^ (j + 2) * 2) by lib_nat]
      show 2 * r + 1 = c * 2 ^ (j + 3); rw [← hK', ← hc]; lib_nat)
  -- small odd primes divide n, not N₀
  have hsmall : ∀ q', Dv (q' + 1) (t + 2) → Dv (q' + 1) (uv t (j + 1) + 2) → Dv (q' + 1) 2 := by
    intro q' hqn hqN
    have h := it_emb (ring (t + 1)) t (j + 1)
    rw [emb_self] at h
    rcases itz (ring (t + 1)) j with hz | hz
    · rw [hz] at h
      have hd := dv_of_emb (t + 1) (uv t (j + 1) + 2 + 2) (by
        rw [emb_add, ← h]; show (ring (t + 1)).add _ ((ring (t + 1)).add ((ring (t + 1)).add (ring (t + 1)).zero (ring (t + 1)).one) (ring (t + 1)).one) = _
        lib_ring)
      exact dv_sub q' _ 2 hqN (dv_trans _ _ _ hqn hd)
    · rw [hz] at h
      have hd := dv_of_emb (t + 1) (uv t (j + 1) + 2 + t) (by
        rw [emb_add, ← h]
        calc _ = emb (ring (t + 1)) (t + 2) := by
              rw [emb_add (ring (t + 1)) t 2]
              show (ring (t + 1)).add ((ring (t + 1)).add (ring (t + 1)).one (ring (t + 1)).one) (emb (ring (t + 1)) t) =
                (ring (t + 1)).add (emb (ring (t + 1)) t) ((ring (t + 1)).add ((ring (t + 1)).add (ring (t + 1)).zero (ring (t + 1)).one) (ring (t + 1)).one)
              lib_ring
          _ = _ := emb_self (t + 1))
      have ht' := dv_sub q' _ t hqN (dv_trans _ _ _ hqn hd)
      exact dv_sub q' t 2 ht' hqn
  have hall : ∀ l, (∀ k, Dv k (l + 1 + 1) → k = 1 ∨ k = l + 1 + 1) → Dv (l + 1 + 1) (uv t (j + 1) + 2) →
      (∃ b, l + 1 + 1 = b * (K' + 3) + 1) ∨ (∃ b, l + 1 + 1 = b * (K' + 3) + (K' + 2)) := by
    intro l hq hdv
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      rw [h2] at hdv
      obtain ⟨r, hr⟩ := hdv
      exact hodd r hr
    · subst hm
      have hx : it (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) (t + 2)) (j + 1) = (ring (2 * m + 1 + 1)).zero := by rw [it_emb, emb_dv _ _ hdv]
      have eL : 2 ^ (j + 1 + 1 + 1) = K' + 3 := hK'.symm
      rcases root2q m hq (j + 1) (Fp2Sqrt.two_ne m) _ hx with hb | hb
      · rw [eL] at hb
        obtain ⟨b, hb⟩ := hb
        exact Or.inl ⟨b, by rw [← hb]⟩
      · rw [eL] at hb
        obtain ⟨b, hb⟩ := hb
        match b, hb with
        | 0, hb => exact absurd (hb.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
        | b + 1, hb => exact Or.inr ⟨b, Nat.succ.inj (by
            show 2 * m + 1 + 1 + 1 + 1 = b * (K' + 3) + (K' + 2) + 1
            rw [hb, Nat.succ_mul]; rfl)⟩
  obtain ⟨c, hc⟩ := hcong
  have hc0 : ∃ c, uv t (j + 1) + 2 = c * (K' + 3) + (K' + 2) := by
    match c, hc with
    | 0, hc => exact absurd (hc.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
    | c + 1, hc => exact ⟨c, Nat.succ.inj (by show uv t (j + 1) + 2 + 1 = c * (K' + 3) + (K' + 2) + 1; rw [hc, Nat.succ_mul]; rfl)⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := hasG K' _ hall _ _ (Nat.le_refl _) (dv_refl _) hc0
  refine ⟨q, hq, ?_, ⟨b + 1, by rw [← hK', hb]; lib_nat⟩⟩
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    rcases EveryPrime.nat_even_odd q with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨r, hr⟩ := dv_trans 2 q _ ⟨i, by rw [hi]; lib_nat⟩ hqN
      exact hodd r hr
    · have hqO : Dv q (ofac (B + 1)) := by
        have hB : 2 * i + 1 ≤ B := by rw [hi] at h; exact h
        have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        rw [hi]; exact dv_ofac (B + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
      have hqn : Dv q (t + 2) := by
        obtain ⟨r, hr⟩ := hqO
        exact ⟨3 * ofac (B + 1) * r, by rw [ht, hr]; lib_nat⟩
      rw [hi] at hqn hqN
      have h2 := hsmall (2 * i) hqn hqN
      have hq2 : 2 ≤ 2 * i + 1 := by
        rw [← hi, hb]; exact Nat.le_trans (Nat.le_add_left 2 K') (Nat.le_add_left _ _)
      obtain ⟨r, hr⟩ := h2
      match r, hr with
      | 0, hr => exact absurd (hr.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
      | r + 1, hr =>
        have hle : 2 * i + 1 ≤ 2 := Nat.le_trans (Nat.le_add_left (2 * i + 1) (r * (2 * i + 1))) (Nat.le_of_eq ((Nat.succ_mul r (2 * i + 1)).symm.trans hr.symm))
        exact odd_not_dv2 i 1 (Nat.le_antisymm hle hq2)

end Two2

#print axioms Two2.it_emb
#print axioms Two2.uv_mod
#print axioms Two2.itz
#print axioms Two2.ofac_odd
#print axioms Two2.dv_ofac
#print axioms Two2.inf_2pow
