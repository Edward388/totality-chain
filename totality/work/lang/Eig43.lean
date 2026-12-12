/-
  lang/Eig43 — T50: **1849a's Hecke theta series is a Hecke eigenform at every prime p ≠ 43**: for m prime to p and 43,
    eig43_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig43_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (with Ram43: c(43n) = 0).  From HeckeMult43, HeckePrime43, Inert43 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inert43
import lang.HeckeEig

namespace Eig43

open FTAChain DetChain LibInt YMChain Frobenius Euc43 Prim43 HeckeMult43

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 43. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring43.ring43 LibInt.intR).mul α β) = (Ring43.ring43 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 43 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 43 * k) (j : Nat) :
    cw43 W ((P + 1 + 1) ^ j * (m + 1)) = (Ring43.ring43 LibInt.intR).mul (cw43 W ((P + 1 + 1) ^ j)) (cw43 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult43 W hW a m s' t' h'
    (fun K e => HeckeEig.not_div (P + 1 + 1) 43 u v huv (Nat.le_of_ble_eq_true rfl) j K (by rw [ha]; exact e)) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig43_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring43.ring43 LibInt.intR).mul α β) = (Ring43.ring43 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring43.ring43 LibInt.intR).one = (Ring43.ring43 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim43 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 43 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 43 * k) (j : Nat) :
    cw43 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring43.ring43 LibInt.intR).add
      ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).add (W π) (W (cj π))) (cw43 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul (W π) (W (cj π))) (cw43 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw43 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime43.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring43.ring43 LibInt.intR).mul α β) = (Ring43.ring43 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : QChar.chi 20 (LibRing.castZ (ZMod.ring (2 * 20 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (j : Nat) :
    cw43 W ((P + 1 + 1) ^ (j + 2)) = (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (Ring43.ring43 LibInt.intR).zero (cw43 W ((P + 1 + 1) ^ (j + 1))))
      ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).neg (W (Inert43.nPi P))) (cw43 W ((P + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, Inert43.cw43_even P W hpr hc (k + 1), Inert43.cw43_even P W hpr hc k]
    show W ((Ring43.ring43 LibInt.intR).mul (pw (Ring43.ring43 LibInt.intR) (Inert43.nPi P) k) (Inert43.nPi P)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, Inert43.cw43_odd P W hc (k + 1), Inert43.cw43_odd P W hc k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig43_inert (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring43.ring43 LibInt.intR).mul α β) = (Ring43.ring43 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : QChar.chi 20 (LibRing.castZ (ZMod.ring (2 * 20 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 43 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 43 * k) (j : Nat) :
    cw43 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (Ring43.ring43 LibInt.intR).zero (cw43 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).neg (W (Inert43.nPi P))) (cw43 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw43 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (inert_rec P W hW hpr hc) j

end Eig43

#print axioms Eig43.parity
#print axioms Eig43.mul_pow
#print axioms Eig43.eig43_split
#print axioms Eig43.inert_rec
#print axioms Eig43.eig43_inert
