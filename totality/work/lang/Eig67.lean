/-
  lang/Eig67 — T50: **4489a's Hecke theta series is a Hecke eigenform at every prime p ≠ 67**: for m prime to p and 67,
    eig67_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig67_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (with Ram67: c(67n) = 0).  From HeckeMult67, HeckePrime67, Inert67 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inert67
import lang.HeckeEig

namespace Eig67

open FTAChain DetChain LibInt YMChain Frobenius Euc67 Prim67 HeckeMult67

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 67. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring67.ring67 LibInt.intR).mul α β) = (Ring67.ring67 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 67 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 67 * k) (j : Nat) :
    cw67 W ((P + 1 + 1) ^ j * (m + 1)) = (Ring67.ring67 LibInt.intR).mul (cw67 W ((P + 1 + 1) ^ j)) (cw67 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult67 W hW a m s' t' h'
    (fun K e => HeckeEig.not_div (P + 1 + 1) 67 u v huv (Nat.le_of_ble_eq_true rfl) j K (by rw [ha]; exact e)) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig67_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring67.ring67 LibInt.intR).mul α β) = (Ring67.ring67 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring67.ring67 LibInt.intR).one = (Ring67.ring67 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim67 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 67 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 67 * k) (j : Nat) :
    cw67 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring67.ring67 LibInt.intR).add
      ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add (W π) (W (cj π))) (cw67 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (W π) (W (cj π))) (cw67 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw67 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime67.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring67.ring67 LibInt.intR).mul α β) = (Ring67.ring67 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1) (j : Nat) :
    cw67 W ((P + 1 + 1) ^ (j + 2)) = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).zero (cw67 W ((P + 1 + 1) ^ (j + 1))))
      ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).neg (W (Inert67.nPi P))) (cw67 W ((P + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, Inert67.cw67_even P W hpr hc (k + 1), Inert67.cw67_even P W hpr hc k]
    show W ((Ring67.ring67 LibInt.intR).mul (pw (Ring67.ring67 LibInt.intR) (Inert67.nPi P) k) (Inert67.nPi P)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, Inert67.cw67_odd P W hc (k + 1), Inert67.cw67_odd P W hc k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig67_inert (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring67.ring67 LibInt.intR).mul α β) = (Ring67.ring67 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : QChar.chi 32 (LibRing.castZ (ZMod.ring (2 * 32 + 1 + 1)) (Int.ofNat (P + 1 + 1))) = -1)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 67 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 67 * k) (j : Nat) :
    cw67 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).zero (cw67 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).neg (W (Inert67.nPi P))) (cw67 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw67 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (inert_rec P W hW hpr hc) j

end Eig67

#print axioms Eig67.parity
#print axioms Eig67.mul_pow
#print axioms Eig67.eig67_split
#print axioms Eig67.inert_rec
#print axioms Eig67.eig67_inert
