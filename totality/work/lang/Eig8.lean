/-
  lang/Eig8 — T50: **256a (ℚ(√−2))'s Hecke theta series is a Hecke eigenform at every odd prime p**: for m prime to p and 2,
    eig8_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig8_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (inert p ≡ 5, 7 mod 8).  From HeckeMult8, HeckePrime8, Sq2Inert8 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Sq2Inert8
import lang.HeckeEig

namespace Eig8

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Sq2Euclid Sq2Prim8 Sq2Unique8 Sq2Prime8 HeckeMult8

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- p^j odd from u p + 2 v = 1. -/
theorem cond_of (p : Nat) (u v : Int) (huv : u * Int.ofNat p + v * 2 = 1) (j a : Nat) (ha : p ^ j = a + 1) : ∃ k, Int.ofNat (a + 1) = 2 * k + 1 := by
  rcases GaussInt.int_even_odd (Int.ofNat (a + 1)) with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact absurd (by rw [ha]; exact hq) (HeckeEig.not_div p 2 u v huv (Nat.le_of_ble_eq_true rfl) j q)
  · exact ⟨q, hq⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 2. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 2 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (j : Nat) :
    cw8 W ((P + 1 + 1) ^ j * (m + 1)) = (Quad.quad LibInt.intR (-2)).mul (cw8 W ((P + 1 + 1) ^ j)) (cw8 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult8 W hW a m s' t' h' (cond_of (P + 1 + 1) u v huv j a ha) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig8_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (hW1 : W (Quad.quad LibInt.intR (-2)).one = (Quad.quad LibInt.intR (-2)).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 2 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (j : Nat) :
    cw8 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Quad.quad LibInt.intR (-2)).add
      ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).add (W π) (W (cj π))) (cw8 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (W π) (W (cj π))) (cw8 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw8 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime8.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7) (j : Nat) :
    cw8 W ((P + 1 + 1) ^ (j + 2)) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).zero (cw8 W ((P + 1 + 1) ^ (j + 1))))
      ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).neg (W (Sq2Inert8.nPi P))) (cw8 W ((P + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, Sq2Inert8.cw8_even P W hpr hc (k + 1), Sq2Inert8.cw8_even P W hpr hc k]
    show W ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) (Sq2Inert8.nPi P) k) (Sq2Inert8.nPi P)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, Sq2Inert8.cw8_odd P W hc (k + 1), Sq2Inert8.cw8_odd P W hc k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig8_inert (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 8 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 8 * K + 7)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 2 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (j : Nat) :
    cw8 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).zero (cw8 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).neg (W (Sq2Inert8.nPi P))) (cw8 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw8 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (inert_rec P W hW hpr hc) j

end Eig8

#print axioms Eig8.parity
#print axioms Eig8.cond_of
#print axioms Eig8.mul_pow
#print axioms Eig8.eig8_split
#print axioms Eig8.inert_rec
#print axioms Eig8.eig8_inert
