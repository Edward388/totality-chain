/-
  lang/Eig11 — T50: **121b's Hecke theta series is a Hecke eigenform at every prime p ≠ 11**: for m prime to p and 11,
    eig11_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig11_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (with Ram11: c(11n) = 0).  From HeckeMult11, HeckePrime11, Inert11 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inert11
import lang.HeckeEig

namespace Eig11

open FTAChain DetChain LibInt YMChain Frobenius Euc11 Prim11 HeckeMult11

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 11. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring11.ring11 LibInt.intR).mul α β) = (Ring11.ring11 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 11 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 11 * k) (j : Nat) :
    cw11 W ((P + 1 + 1) ^ j * (m + 1)) = (Ring11.ring11 LibInt.intR).mul (cw11 W ((P + 1 + 1) ^ j)) (cw11 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult11 W hW a m s' t' h'
    (fun K e => HeckeEig.not_div (P + 1 + 1) 11 u v huv (Nat.le_of_ble_eq_true rfl) j K (by rw [ha]; exact e)) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig11_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring11.ring11 LibInt.intR).mul α β) = (Ring11.ring11 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring11.ring11 LibInt.intR).one = (Ring11.ring11 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim11 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 11 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 11 * k) (j : Nat) :
    cw11 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring11.ring11 LibInt.intR).add
      ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).add (W π) (W (cj π))) (cw11 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).mul (W π) (W (cj π))) (cw11 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw11 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime11.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring11.ring11 LibInt.intR).mul α β) = (Ring11.ring11 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) (j : Nat) :
    cw11 W ((P + 1 + 1) ^ (j + 2)) = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul (Ring11.ring11 LibInt.intR).zero (cw11 W ((P + 1 + 1) ^ (j + 1))))
      ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).neg (W (Inert11.nPi P))) (cw11 W ((P + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, Inert11.cw11_even P W hpr hc (k + 1), Inert11.cw11_even P W hpr hc k]
    show W ((Ring11.ring11 LibInt.intR).mul (pw (Ring11.ring11 LibInt.intR) (Inert11.nPi P) k) (Inert11.nPi P)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, Inert11.cw11_odd P W hc (k + 1), Inert11.cw11_odd P W hc k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig11_inert (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring11.ring11 LibInt.intR).mul α β) = (Ring11.ring11 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 11 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 11 * k) (j : Nat) :
    cw11 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring11.ring11 LibInt.intR).add ((Ring11.ring11 LibInt.intR).mul (Ring11.ring11 LibInt.intR).zero (cw11 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring11.ring11 LibInt.intR).neg ((Ring11.ring11 LibInt.intR).mul ((Ring11.ring11 LibInt.intR).neg (W (Inert11.nPi P))) (cw11 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw11 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (inert_rec P W hW hpr hc) j

end Eig11

#print axioms Eig11.parity
#print axioms Eig11.mul_pow
#print axioms Eig11.eig11_split
#print axioms Eig11.inert_rec
#print axioms Eig11.eig11_inert
