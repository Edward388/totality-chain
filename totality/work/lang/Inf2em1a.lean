/-
  lang/Inf2em1a — T43, cycle 504: Euclid descent for a class c with allowed factors {1, c} mod L, and the 2-adic size of
  v_j(x² + 2) + 1 for odd x.

    cofactorG   (bL + 1)·N′ = aL + c, c < L ⇒ N′ ≡ c (mod L)
    hasGc       every prime factor of N₀ is ≡ 1 or ≡ c (mod L), c ≥ 2, N | N₀, N ≡ c ⇒ a prime q | N with q ≡ c (mod L)
    uv_exact    x odd: uv(x², j) + 3 = 2^(j+2)·odd and uv(x², j) + 1 = 2·odd   (v + 1 = (u + 1)(u + 3), Two2Inf.uv)
    it_two      v_j(2) = 2
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Two2Inf
import lang.ChebInf
import lang.LucMul

namespace Two2

open FTAChain ZMod Cheb

theorem cofactorG (L' b N' a c : Nat) (hc : c < L' + 1) (h : (b * (L' + 1) + 1) * N' = a * (L' + 1) + c) :
    ∃ d, N' = d * (L' + 1) + c :=
  match modC L' N' with
  | ⟨d, r, hd, hr⟩ => by
    have e : (b * (L' + 1) + 1) * N' = (b * (L' + 1) * d + b * r + d) * (L' + 1) + r := by rw [hd]; lib_nat
    rw [e] at h
    exact ⟨d, by rw [hd, Nine.uniq_rem (L' + 1) _ _ r c hr hc h]⟩

theorem hasGc (L' c' N0 : Nat) (hcL : c' + 2 < L' + 1)
    (hall : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) N0 →
      (∃ a, l + 1 + 1 = a * (L' + 1) + 1) ∨ (∃ a, l + 1 + 1 = a * (L' + 1) + (c' + 2))) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * (L' + 1) + (c' + 2)) →
    ∃ q, (∀ e, Dv e q → e = 1 ∨ e = q) ∧ (∃ b, q = b * (L' + 1) + (c' + 2)) ∧ Dv q N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    obtain ⟨l, hl', hmin⟩ := lp_exists (a * (L' + 1) + c')
    have hq := lp_prime _ l hl' hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl'
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases hall l hq hlN0 with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨N', hN'⟩ := hlN
      obtain ⟨d, hd⟩ := cofactorG L' b N' a (c' + 2) hcL (by rw [← hb, ← ha, hN']; lib_nat)
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hd]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      obtain ⟨q, hq', hqL, hqN⟩ := hasGc L' c' N0 hcL hall G N' hlt hN'0 ⟨d, hd⟩
      exact ⟨q, hq', hqL, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩

theorem uv_exact (x0 : Nat) : ∀ j, ∃ e f, uv ((2 * x0 + 1) * (2 * x0 + 1)) j + 3 = 2 ^ (j + 2) * (2 * e + 1) ∧
    uv ((2 * x0 + 1) * (2 * x0 + 1)) j + 1 = 2 * (2 * f + 1)
  | 0 => by
    rcases EveryPrime.nat_even_odd x0 with ⟨s, hs⟩ | ⟨s, hs⟩
    · refine ⟨2 * s * s + s, x0 * x0 + x0, ?_, ?_⟩
      · show (2 * x0 + 1) * (2 * x0 + 1) + 3 = 2 * 2 * (2 * (2 * s * s + s) + 1)
        rw [hs]; lib_nat
      · show (2 * x0 + 1) * (2 * x0 + 1) + 1 = _
        lib_nat
    · refine ⟨2 * s * s + 3 * s + 1, x0 * x0 + x0, ?_, ?_⟩
      · show (2 * x0 + 1) * (2 * x0 + 1) + 3 = 2 * 2 * (2 * (2 * s * s + 3 * s + 1) + 1)
        rw [hs]; lib_nat
      · show (2 * x0 + 1) * (2 * x0 + 1) + 1 = _
        lib_nat
  | j + 1 => by
    obtain ⟨e, f, he, hf⟩ := uv_exact x0 j
    show ∃ e f, uv _ j * uv _ j + (uv _ j + uv _ j + uv _ j + uv _ j) + 3 = 2 ^ (j + 2) * 2 * (2 * e + 1) ∧
      uv _ j * uv _ j + (uv _ j + uv _ j + uv _ j + uv _ j) + 1 = 2 * (2 * f + 1)
    generalize uv ((2 * x0 + 1) * (2 * x0 + 1)) j = u at he hf
    have hP : 1 ≤ 2 ^ (j + 1) * (2 * (2 * e * f + e + f) + 1) :=
      Nat.mul_le_mul (pow_pos' 2 (Nat.le_add_left 1 1) (j + 1)) (Nat.le_add_left 1 _)
    obtain ⟨P', hP'⟩ := le_dest2 1 _ hP
    have key : u * u + (u + u + u + u) + 3 = (u + 1) * (u + 3) := by lib_nat
    refine ⟨2 * e * f + e + f, P', ?_, ?_⟩
    · rw [key, he, hf]
      show 2 * (2 * f + 1) * (2 ^ (j + 1) * 2 * (2 * e + 1)) = 2 ^ (j + 1) * 2 * 2 * (2 * (2 * e * f + e + f) + 1)
      generalize 2 ^ (j + 1) = X; lib_nat
    · apply Cheb.add_rc 2
      calc u * u + (u + u + u + u) + 1 + 2 = (u + 1) * (u + 3) := by lib_nat
        _ = 2 * (2 * f + 1) * (2 ^ (j + 1) * 2 * (2 * e + 1)) := by rw [he, hf]; rfl
        _ = 4 * (2 ^ (j + 1) * (2 * (2 * e * f + e + f) + 1)) := by generalize 2 ^ (j + 1) = X; lib_nat
        _ = 4 * (P' + 1) := by rw [hP']
        _ = 2 * (2 * P' + 1) + 2 := by lib_nat

theorem it_two {R : Type} (K : DetChain.CRing R) : ∀ j, it K (K.add K.one K.one) j = K.add K.one K.one
  | 0 => rfl
  | j + 1 => by
    show K.add (K.mul (it K (K.add K.one K.one) j) (it K (K.add K.one K.one) j)) (K.neg (K.add K.one K.one)) = _
    rw [it_two K j]; lib_ring

end Two2

#print axioms Two2.cofactorG
#print axioms Two2.hasGc
#print axioms Two2.uv_exact
#print axioms Two2.it_two
