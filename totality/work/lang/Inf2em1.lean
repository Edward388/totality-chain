/-
  lang/Inf2em1 — T43, cycle 505: **p ≡ 2^(j+2) − 1 (mod 2^(j+3)) beyond every bound, for every j** (7 mod 16, 15 mod 32, …).

  x = O (odd factorial up to B), N₀ = v_j(x² + 2) = uv(x², j) + 2 ≡ 2^(j+2) − 1 (mod 2^(j+3)) and odd (Inf2em1a.uv_exact).
  Every prime factor q of N₀ is odd with a root of v_j(x² + 2), so q ≡ 1 or 2^(j+2) − 1 (Two2m.root2m); some factor is in the
  second class (hasGc). An odd q ≤ B divides x, and then N₀ ≡ v_j(2) = 2 (mod q), impossible.
  With Inf3mod8 (j = 0) and InfCycloPow/Inf2e1/Two2Inf this gives every class a mod 2^k with a² ≡ 1, i.e. every Euclidean class.
    inf_2em1
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inf2em1a
import lang.Two2m
import lang.Fp2Sqrt

namespace Two2

open FTAChain ZMod Cheb

theorem inf_2em1 (j B : Nat) : ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ Dv (2 ^ (j + 3)) (p + 1 + 2 ^ (j + 2)) := by
  have h3 : 3 ≤ 2 ^ (j + 2) := Nat.le_trans (Nat.le_add_left 3 1)
    (Nat.mul_le_mul (Nat.mul_le_mul (pow_pos' 2 (Nat.le_add_left 1 1) j) (Nat.le_refl 2)) (Nat.le_refl 2))
  obtain ⟨c', hc'⟩ := le_dest2 3 _ h3
  have hL : 2 ^ (j + 3) = 2 * c' + 5 + 1 := by
    show 2 ^ (j + 2) * 2 = _; rw [← hc']; lib_nat
  obtain ⟨a, ha⟩ := ofac_odd (B + 1)
  obtain ⟨e, f, he, hf⟩ := uv_exact a j
  rw [← ha] at he hf
  generalize hx : ofac (B + 1) = x at he hf ha
  -- N₀ = uv(x², j) + 2
  have hcls : uv (x * x) j + 2 = e * (2 * c' + 5 + 1) + (c' + 2) := by
    apply add_rc 1
    calc uv (x * x) j + 2 + 1 = 2 ^ (j + 2) * (2 * e + 1) := he
      _ = (c' + 3) * (2 * e + 1) := by rw [hc']
      _ = _ := by lib_nat
  have hodd : ∀ r, uv (x * x) j + 2 = r * 2 → False := fun r hr => by
    apply InfSplit.odd_not_dv2 (2 * f + 1) r
    rw [← hr]
    calc 2 * (2 * f + 1) + 1 = uv (x * x) j + 1 + 1 := by rw [hf]
      _ = _ := rfl
  -- q odd prime dividing N₀ has the root
  have hall : ∀ l, (∀ k, Dv k (l + 1 + 1) → k = 1 ∨ k = l + 1 + 1) → Dv (l + 1 + 1) (uv (x * x) j + 2) →
      (∃ b, l + 1 + 1 = b * (2 * c' + 5 + 1) + 1) ∨ (∃ b, l + 1 + 1 = b * (2 * c' + 5 + 1) + (c' + 2)) := by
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
      have hit := it_emb (ring (2 * m + 1 + 1)) (x * x) j
      rw [emb_dv _ _ hdv, emb_add, emb_mul] at hit
      have hx2 : emb (ring (2 * m + 1 + 1)) 2 = (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one := by
        show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one = _
        lib_ring
      rw [hx2] at hit
      rcases root2m m hq j (Fp2Sqrt.two_ne m) _ hit with hb | hb
      · rw [hL] at hb
        obtain ⟨b, hb⟩ := hb
        exact Or.inl ⟨b, by rw [← hb]⟩
      · rw [hL, ← hc'] at hb
        obtain ⟨b, hb⟩ := hb
        match b, hb with
        | 0, hb => exact absurd (hb.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
        | b + 1, hb =>
          refine Or.inr ⟨b, add_rc (c' + 3 + 1) _ _ ?_⟩
          calc 2 * m + 1 + 1 + 1 + (c' + 3 + 1) = 2 * m + 1 + 1 + 1 + 1 + (c' + 3) := by lib_nat
            _ = (b + 1) * (2 * c' + 5 + 1) := hb
            _ = _ := by lib_nat
  have hcL : c' + 2 < 2 * c' + 5 + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right (c' + 2) (c' + 3)) (Nat.le_of_eq (by lib_nat)))
  obtain ⟨q, hq, ⟨b, hb⟩, hqN⟩ := hasGc (2 * c' + 5) c' _ hcL hall _ _ (Nat.le_refl _) (dv_refl _) ⟨e, hcls⟩
  refine ⟨q, hq, ?_, ⟨b + 1, by rw [hL, hb, ← hc']; lib_nat⟩⟩
  cases Nat.lt_or_ge B q with
  | inl h => exact h
  | inr h =>
    exfalso
    rcases EveryPrime.nat_even_odd q with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨r, hr⟩ := dv_trans 2 q _ ⟨i, by rw [hi]; lib_nat⟩ hqN
      exact hodd r hr
    · have hqx : Dv q x := by
        have hB : 2 * i + 1 ≤ B := by rw [hi] at h; exact h
        have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        rw [← hx, hi]; exact dv_ofac (B + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
      rw [hi] at hqx hqN
      have hit := it_emb (ring (2 * i)) (x * x) j
      rw [emb_dv _ _ hqN, emb_add, emb_mul, emb_dv _ _ hqx] at hit
      have h2 : emb (ring (2 * i)) 2 = (ring (2 * i)).zero := by
        have e2 : (ring (2 * i)).add ((ring (2 * i)).mul (ring (2 * i)).zero (ring (2 * i)).zero) (emb (ring (2 * i)) 2) =
            (ring (2 * i)).add (ring (2 * i)).one (ring (2 * i)).one := by
          show _ = (ring (2 * i)).add (ring (2 * i)).one (ring (2 * i)).one
          show (ring (2 * i)).add _ ((ring (2 * i)).add ((ring (2 * i)).add (ring (2 * i)).zero (ring (2 * i)).one) (ring (2 * i)).one) = _
          lib_ring
        rw [e2, it_two] at hit
        rw [show emb (ring (2 * i)) 2 = (ring (2 * i)).add (ring (2 * i)).one (ring (2 * i)).one by
          show (ring (2 * i)).add ((ring (2 * i)).add (ring (2 * i)).zero (ring (2 * i)).one) (ring (2 * i)).one = _; lib_ring]
        exact hit
      obtain ⟨r, hr⟩ := dv_of_emb (2 * i) 2 h2
      have hq3 : 2 ≤ 2 * i := by
        have h22 : 2 ≤ 2 * i + 1 := Nat.le_trans (Nat.le_add_left 2 c') (by rw [← hi, hb]; exact Nat.le_add_left _ _)
        match i, h22 with
        | 0, h22 => exact absurd h22 (Nat.not_succ_le_self 1)
        | i + 1, _ => exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.mul_le_mul_left 2 (Nat.le_add_left 1 i))
      match r, hr with
      | 0, hr => exact absurd (hr.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
      | r + 1, hr =>
        have hle : 2 * i + 1 ≤ 2 := Nat.le_trans (Nat.le_add_left (2 * i + 1) (r * (2 * i + 1))) (Nat.le_of_eq ((Nat.succ_mul r (2 * i + 1)).symm.trans hr.symm))
        exact Nat.not_succ_le_self 2 (Nat.le_trans (Nat.succ_le_succ hq3) hle)

end Two2

#print axioms Two2.inf_2em1
