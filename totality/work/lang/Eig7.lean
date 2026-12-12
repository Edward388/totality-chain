/-
  lang/Eig7 — T50: **49a's Hecke theta series is a Hecke eigenform at every prime p ≠ 7**: for m prime to p and 7,
    eig7_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig7_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (with Ram7: c(7n) = 0).  From HeckeMult7, HeckePrime7, Inert7 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inert7
import lang.HeckeEig

namespace Eig7

open FTAChain DetChain LibInt YMChain Frobenius Euc7 Prim7 HeckeMult7

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 7. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring7.ring7 LibInt.intR).mul α β) = (Ring7.ring7 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 7 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 7 * k) (j : Nat) :
    cw7 W ((P + 1 + 1) ^ j * (m + 1)) = (Ring7.ring7 LibInt.intR).mul (cw7 W ((P + 1 + 1) ^ j)) (cw7 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult7 W hW a m s' t' h'
    (fun K e => HeckeEig.not_div (P + 1 + 1) 7 u v huv (Nat.le_of_ble_eq_true rfl) j K (by rw [ha]; exact e)) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig7_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring7.ring7 LibInt.intR).mul α β) = (Ring7.ring7 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring7.ring7 LibInt.intR).one = (Ring7.ring7 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim7 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 7 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 7 * k) (j : Nat) :
    cw7 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring7.ring7 LibInt.intR).add
      ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).add (W π) (W (cj π))) (cw7 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring7.ring7 LibInt.intR).neg ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (W π) (W (cj π))) (cw7 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw7 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime7.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring7.ring7 LibInt.intR).mul α β) = (Ring7.ring7 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6) (j : Nat) :
    cw7 W ((P + 1 + 1) ^ (j + 2)) = (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul (Ring7.ring7 LibInt.intR).zero (cw7 W ((P + 1 + 1) ^ (j + 1))))
      ((Ring7.ring7 LibInt.intR).neg ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).neg (W (Inert7.nPi P))) (cw7 W ((P + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, Inert7.cw7_even P W hpr hc (k + 1), Inert7.cw7_even P W hpr hc k]
    show W ((Ring7.ring7 LibInt.intR).mul (pw (Ring7.ring7 LibInt.intR) (Inert7.nPi P) k) (Inert7.nPi P)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, Inert7.cw7_odd P W hc (k + 1), Inert7.cw7_odd P W hc k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig7_inert (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring7.ring7 LibInt.intR).mul α β) = (Ring7.ring7 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 7 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 5 ∨ Int.ofNat (P + 1 + 1) = 7 * K + 6)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 7 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 7 * k) (j : Nat) :
    cw7 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul (Ring7.ring7 LibInt.intR).zero (cw7 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring7.ring7 LibInt.intR).neg ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).neg (W (Inert7.nPi P))) (cw7 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw7 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (inert_rec P W hW hpr hc) j

end Eig7

#print axioms Eig7.parity
#print axioms Eig7.mul_pow
#print axioms Eig7.eig7_split
#print axioms Eig7.inert_rec
#print axioms Eig7.eig7_inert
