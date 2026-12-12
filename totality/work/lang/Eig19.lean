/-
  lang/Eig19 — T50: **361a's Hecke theta series is a Hecke eigenform at every prime p ≠ 19**: for m prime to p and 19,
    eig19_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig19_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (with Ram19: c(19n) = 0).  From HeckeMult19, HeckePrime19, Inert19 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inert19
import lang.HeckeEig

namespace Eig19

open FTAChain DetChain LibInt YMChain Frobenius Euc19 Prim19 HeckeMult19

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 19. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 19 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 19 * k) (j : Nat) :
    cw19 W ((P + 1 + 1) ^ j * (m + 1)) = (Ring19.ring19 LibInt.intR).mul (cw19 W ((P + 1 + 1) ^ j)) (cw19 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult19 W hW a m s' t' h'
    (fun K e => HeckeEig.not_div (P + 1 + 1) 19 u v huv (Nat.le_of_ble_eq_true rfl) j K (by rw [ha]; exact e)) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig19_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring19.ring19 LibInt.intR).one = (Ring19.ring19 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 19 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 19 * k) (j : Nat) :
    cw19 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring19.ring19 LibInt.intR).add
      ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).add (W π) (W (cj π))) (cw19 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (W π) (W (cj π))) (cw19 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw19 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime19.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (j : Nat) :
    cw19 W ((P + 1 + 1) ^ (j + 2)) = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (Ring19.ring19 LibInt.intR).zero (cw19 W ((P + 1 + 1) ^ (j + 1))))
      ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).neg (W (Inert19.nPi P))) (cw19 W ((P + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, Inert19.cw19_even P W hpr hc (k + 1), Inert19.cw19_even P W hpr hc k]
    show W ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) (Inert19.nPi P) k) (Inert19.nPi P)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, Inert19.cw19_odd P W hc (k + 1), Inert19.cw19_odd P W hc k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig19_inert (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 19 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 19 * k) (j : Nat) :
    cw19 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (Ring19.ring19 LibInt.intR).zero (cw19 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).neg (W (Inert19.nPi P))) (cw19 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw19 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (inert_rec P W hW hpr hc) j

end Eig19

#print axioms Eig19.parity
#print axioms Eig19.mul_pow
#print axioms Eig19.eig19_split
#print axioms Eig19.inert_rec
#print axioms Eig19.eig19_inert
