/-
  lang/TwoPrime — T43, cycle 418: tools for p ≡ 1 (mod ℓ₁^a ℓ₂^b) without Φ_N.

    gN y k            1 + y + … + y^(k−1) in ℕ;   gN_add, gN_split: gN(y, p q) = gN(y, p)·gN(y^p, q)
    emb_gN            its image in a commutative ring is Cheb.geo
    copr_div          A·B = D·C, D ≥ 1, no prime divides both A and C  ⟹  A | D     (Euclid's lemma, descent on A)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Cyclo2l

namespace TwoPrime

open FTAChain Cheb

def gN (y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => gN y k + y ^ k

theorem pow_add' (y m : Nat) : ∀ p, y ^ (m + p) = y ^ m * y ^ p
  | 0 => (Nat.mul_one _).symm
  | p + 1 => by
    show y ^ (m + p) * y = y ^ m * (y ^ p * y)
    rw [pow_add' y m p]; generalize y ^ m = U; generalize y ^ p = V; lib_nat

theorem gN_add (y m : Nat) : ∀ p, gN y (m + p) = gN y m + y ^ m * gN y p
  | 0 => by show gN y m = gN y m + y ^ m * 0; rw [Nat.mul_zero, Nat.add_zero]
  | p + 1 => by
    show gN y (m + p) + y ^ (m + p) = gN y m + y ^ m * (gN y p + y ^ p)
    rw [gN_add y m p, pow_add']
    generalize gN y m = G; generalize gN y p = H; generalize y ^ m = U; generalize y ^ p = V; lib_nat

theorem pow_mul' (y a : Nat) : ∀ b, y ^ (a * b) = (y ^ a) ^ b
  | 0 => rfl
  | b + 1 => by
    show y ^ (a * b + a) = (y ^ a) ^ b * y ^ a
    rw [pow_add', pow_mul' y a b]

theorem gN_split (y p : Nat) : ∀ q, gN y (p * q) = gN y p * gN (y ^ p) q
  | 0 => by show 0 = gN y p * 0; rw [Nat.mul_zero]
  | q + 1 => by
    show gN y (p * q + p) = gN y p * (gN (y ^ p) q + (y ^ p) ^ q)
    rw [gN_add, gN_split y p q, ← pow_mul']
    generalize gN y p = G; generalize gN (y ^ p) q = H; generalize y ^ (p * q) = U; lib_nat

theorem emb_gN {R : Type} (K : DetChain.CRing R) (y : Nat) : ∀ k, emb K (gN y k) = geo K (emb K y) k
  | 0 => rfl
  | k + 1 => by
    show emb K (gN y k + y ^ k) = K.add (geo K (emb K y) k) (Frobenius.pw K (emb K y) k)
    rw [emb_add, emb_gN K y k, Cyclo2l.emb_pow]

theorem copr_div (C B : Nat) : ∀ G A D, A ≤ G → 1 ≤ A → 1 ≤ D →
    (∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) A → Dv (l + 1 + 1) C → False) →
    A * B = D * C → Dv A D
  | 0, _, _, hAG, hA1, _, _, _ => absurd (Nat.le_trans hA1 hAG) (Nat.not_succ_le_zero 0)
  | G + 1, A, D, hAG, hA1, hD1, hno, hABDC => by
    obtain ⟨A', hA'⟩ := le_dest2 1 A hA1
    match A', hA' with
    | 0, hA' => exact ⟨D, by rw [← hA']; lib_nat⟩
    | n + 1, hA' =>
      obtain ⟨l, hl, hmin⟩ := lp_exists n
      have hpr := lp_prime _ l hl hmin
      have hlA : Dv (l + 1 + 1) A := by rw [← hA']; show Dv (l + 1 + 1) (n + 1 + 1); exact hl
      obtain ⟨D', hD'⟩ := le_dest2 1 D hD1
      have hDC : Dv (l + 1 + 1) ((D' + 1) * C) := by
        obtain ⟨s, hs⟩ := hlA
        exact ⟨s * B, by rw [hD', ← hABDC, hs]; lib_nat⟩
      rcases euclid_core (l) D' C hpr hDC with hD | hC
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
        obtain ⟨r, hr⟩ := copr_div C B G A2 D2 hlt hA2pos hD2pos
          (fun l' hp h1 h2 => hno l' hp (dv_trans _ _ _ h1 ⟨l + 1 + 1, by rw [hA2]; lib_nat⟩) h2) hcan
        exact ⟨r, by rw [hD2, hA2, hr]; lib_nat⟩
      · exact absurd hC (fun hC => hno l hpr hlA hC)

end TwoPrime

#print axioms TwoPrime.pow_add'
#print axioms TwoPrime.gN_add
#print axioms TwoPrime.pow_mul'
#print axioms TwoPrime.gN_split
#print axioms TwoPrime.emb_gN
#print axioms TwoPrime.copr_div
