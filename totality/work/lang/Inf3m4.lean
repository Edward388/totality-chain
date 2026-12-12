/-
  lang/Inf3m4 — T43, cycle 531: **p ≡ 3 (mod 4), p ≡ 1 (mod ℓ) beyond every bound, for every odd prime ℓ**
  (the class a ≡ −1 mod 4, a ≡ 1 mod ℓ of (ℤ/4ℓ)^×; Euclidean polynomial Φ_ℓ).

  y = 2ℓ·O (O the odd factorial), G = Φ_ℓ(y) = gN(y, ℓ) = 1 + y + y²·X ≡ 3 (mod 4) since y ≡ 2 (mod 4). A prime r | G has
  ord_r y = ℓ (PhiInv.ord_prime), so ℓ | r − 1; r ∤ y (G ≡ 1 mod y), so r is odd and > B. Prime factors are odd, so ≡ 1 or 3 (mod 4),
  and ChebPowInf.hasG (modulus 4) gives one ≡ 3 (mod 4).
    g_mod4, inf_3m4
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.PhiInv
import lang.ChebPowInf
import lang.Two2Inf
import lang.TwoPrimeInf
import lang.Cyclo2l

namespace Cheb

open FTAChain ZMod TwoPrime

theorem g_mod4 (u j : Nat) : ∃ k, gN (2 * (2 * u + 1)) (j + 1 + 1) = k * 4 + 3 := by
  rw [show j + 1 + 1 = 1 + (1 + j) by lib_nat, gN_one, gN_one]
  generalize gN (2 * (2 * u + 1)) j = X
  exact ⟨u + (2 * u + 1) * (2 * u + 1) * X, by lib_nat⟩

theorem inf_3m4 (c B : Nat) (hl : ∀ e, Dv e (2 * c + 1 + 1 + 1) → e = 1 ∨ e = 2 * c + 1 + 1 + 1) :
    ∃ p, (∀ e, Dv e p → e = 1 ∨ e = p) ∧ B < p ∧ (∃ k, p = 4 * k + 3) ∧ ∃ q, p = q * (2 * c + 1 + 1 + 1) + 1 := by
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + 1)
  -- y = 2·(ℓ·O), ℓ·O odd
  have hodd : (2 * c + 1 + 1 + 1) * Two2.ofac (B + 1) = 2 * ((2 * c + 1 + 1 + 1) * a + c + 1) + 1 := by rw [ha]; lib_nat
  generalize hy : 2 * ((2 * c + 1 + 1 + 1) * Two2.ofac (B + 1)) = y
  have hy' : y = 2 * (2 * ((2 * c + 1 + 1 + 1) * a + c + 1) + 1) := by rw [← hy, hodd]
  obtain ⟨k0, hk0⟩ := g_mod4 ((2 * c + 1 + 1 + 1) * a + c + 1) (2 * c + 1)
  rw [← hy'] at hk0
  have hly : Dv (2 * c + 1 + 1 + 1) y := ⟨2 * Two2.ofac (B + 1), by rw [← hy]; lib_nat⟩
  -- G ≡ 1 (mod y): no prime factor divides y
  have hG1 : gN y (2 * c + 1 + 1 + 1) = 1 + y * gN y (2 * c + 1 + 1) := by
    show gN y ((2 * c + 1 + 1) + 1) = _
    rw [Nat.add_comm _ 1, gN_one]
  have hcop : ∀ l, Dv (l + 1 + 1) (gN y (2 * c + 1 + 1 + 1)) → Dv (l + 1 + 1) y → False := fun l h1 h2 => by
    rw [hG1] at h1
    exact dv_one_absurd l (dv_sub (l + 1) (y * gN y (2 * c + 1 + 1)) 1 (dv_trans _ _ _ h2 ⟨gN y (2 * c + 1 + 1), Nat.mul_comm _ _⟩)
      (by rw [Nat.add_comm (y * gN y (2 * c + 1 + 1)) 1]; exact h1))
  have h2y : Dv 2 y := ⟨(2 * c + 1 + 1 + 1) * Two2.ofac (B + 1), by rw [← hy]; lib_nat⟩
  -- every prime factor is odd: ≡ 1 or 3 (mod 4)
  have hall : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) (gN y (2 * c + 1 + 1 + 1)) →
      (∃ a, l + 1 + 1 = a * (1 + 3) + 1) ∨ (∃ a, l + 1 + 1 = a * (1 + 3) + (1 + 2)) := by
    intro l hq hdv
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      exact hcop l hdv (by rw [h2]; exact h2y)
    · rcases EveryPrime.nat_even_odd m with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨i, by rw [hm, hi]; lib_nat⟩
      · exact Or.inl ⟨i + 1, by rw [hm, hi]; lib_nat⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqG⟩ := hasG 1 _ hall _ _ (Nat.le_refl _) (dv_refl _) ⟨k0, by rw [hk0]⟩
  have hq2 : 2 ≤ q := by rw [hb]; exact Nat.le_add_left _ _
  obtain ⟨q', hq'⟩ := le_dest2 2 q hq2
  rw [← hq'] at hq hqG hb
  have hq'' : ∀ e, Dv e (q' + 1 + 1) → e = 1 ∨ e = q' + 1 + 1 := hq
  have hqy : Dv (q' + 1 + 1) y → False := hcop q' hqG
  refine ⟨q' + 2, hq, ?_, ⟨b, by show q' + 1 + 1 = _; rw [hb]; lib_nat⟩, ?_⟩
  · cases Nat.lt_or_ge B (q' + 2) with
    | inl h => exact h
    | inr h =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · rcases hq'' 2 ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · exact hqy (by rw [← e]; exact h2y)
      · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        have hB : 2 * i + 1 ≤ B := by rw [hi] at h; exact h
        have hqO := Two2.dv_ofac (B + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        apply hqy
        show Dv (q' + 2) y
        rw [hi, ← hy]
        exact dv_trans _ _ _ hqO ⟨2 * (2 * c + 1 + 1 + 1), by lib_nat⟩
  · -- ℓ | q − 1
    have hO := PhiInv.ord_prime (2 * c + 1) q' y hl hly hqG
    rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      rcases hq'' 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact hqy (by rw [← e]; exact h2y)
    · subst hm
      have hX0 : emb (ring (2 * m + 1 + 1)) y ≠ (ring (2 * m + 1 + 1)).zero := fun e => hqy (dv_of_emb _ _ e)
      obtain ⟨r, hr⟩ := hO.2 _ (Cyclo2l.ferm1 m hq'' _ hX0)
      exact ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩

end Cheb

#print axioms Cheb.g_mod4
#print axioms Cheb.inf_3m4
