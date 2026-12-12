/-
  lang/Eig3 — T50: **27a/36a (ℤ[ω])'s Hecke theta series is a Hecke eigenform at every prime p ≠ 3**: for m prime to p and 3,
    eig3_split   p = ππ̄ split:  c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eig3_inert   p inert:       c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  (inert p = 3t + 2).  From HeckeMult3, HeckePrime3, EisInert3 through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.EisInert3
import lang.HeckePrime3
import lang.HeckeEig

namespace Eig3

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius EisEuclid EisPrim EisUnique3 EisPrime3 HeckeMult3

variable (P : Nat)

theorem parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

/-- p^j prime to 3 from u p + 3 v = 1. -/
theorem cond_of (p : Nat) (u v : Int) (huv : u * Int.ofNat p + v * 3 = 1) (j a : Nat) (ha : p ^ j = a + 1) : C3 (Int.ofNat (a + 1)) := by
  obtain ⟨q, hq | hq | hq⟩ := EisPrim.res3 (Int.ofNat (a + 1))
  · exact absurd (by rw [ha]; exact hq) (HeckeEig.not_div p 3 u v huv (Nat.le_of_ble_eq_true rfl) j q)
  · exact ⟨q, Or.inl hq⟩
  · exact ⟨q + -1, Or.inr (by rw [hq]; lib_int)⟩

/-- c(p^j m) = c(p^j) c(m) for m prime to p and 3. -/
theorem mul_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 3 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : C3 (Int.ofNat (m + 1))) (j : Nat) :
    cw3 W ((P + 1 + 1) ^ j * (m + 1)) = (Cyclo3.cyc3 LibInt.intR).mul (cw3 W ((P + 1 + 1) ^ j)) (cw3 W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  exact hecke_mult3 W hW a m s' t' h' (cond_of (P + 1 + 1) u v huv j a ha) hm

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eig3_split (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo3.cyc3 LibInt.intR).one = (Cyclo3.cyc3 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim3 π)
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 3 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : C3 (Int.ofNat (m + 1))) (j : Nat) :
    cw3 W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Cyclo3.cyc3 LibInt.intR).add
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (W π) (W (cj π))) (cw3 W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (W π) (W (cj π))) (cw3 W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw3 W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime3.cw3_rec P W hW hW1 hp π hπ pπ) j

/-- Inert p: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (t : Nat) (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1) (j : Nat) :
    cw3 W ((3 * t + 1 + 1) ^ (j + 2)) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (cw3 W ((3 * t + 1 + 1) ^ (j + 1))))
      ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).neg (W (EisInert3.nPi t))) (cw3 W ((3 * t + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, EisInert3.cw3_even t W hpr (k + 1), EisInert3.cw3_even t W hpr k]
    show W ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) (EisInert3.nPi t) k) (EisInert3.nPi t)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, EisInert3.cw3_odd t W (k + 1), EisInert3.cw3_odd t W k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eig3_inert (t : Nat) (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo3.cyc3 LibInt.intR).mul α β) = (Cyclo3.cyc3 LibInt.intR).mul (W α) (W β))
    (hpr : ∀ d, Dv d (3 * t + 1 + 1) → d = 1 ∨ d = 3 * t + 1 + 1)
    (u v : Int) (huv : u * Int.ofNat (3 * t + 1 + 1) + v * 3 = 1) (m : Nat) (s t' : Int) (hst : s * Int.ofNat (3 * t + 1 + 1) + t' * Int.ofNat (m + 1) = 1)
    (hm : C3 (Int.ofNat (m + 1))) (j : Nat) :
    cw3 W ((3 * t + 1 + 1) ^ (j + 2) * (m + 1)) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (cw3 W ((3 * t + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).neg (W (EisInert3.nPi t))) (cw3 W ((3 * t + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw3 W) (3 * t + 1 + 1) (m + 1) (mul_pow (3 * t) W hW u v huv m s t' hst hm) _ _ (inert_rec t W hW hpr) j

end Eig3

#print axioms Eig3.parity
#print axioms Eig3.cond_of
#print axioms Eig3.mul_pow
#print axioms Eig3.eig3_split
#print axioms Eig3.inert_rec
#print axioms Eig3.eig3_inert
