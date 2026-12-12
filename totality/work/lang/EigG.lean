/-
  lang/EigG — T50: **32a (ℤ[i])'s Hecke theta series is a Hecke eigenform at every odd prime**: for odd m prime to p,
    eigG_split   p = a² + b²:   c(p^(j+2) m) = (W(π) + W(π̄)) c(p^(j+1) m) − W(π)W(π̄) c(p^j m)
    eigG_inert   p = 4r + 3:    c(p^(j+2) m) = W(−p) c(p^j m)   (and c(p^(2k+1) m) = 0)
  From HeckeMultW, HeckePrimeW, HeckeInertW through HeckeEig.lift2.
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.HeckeInertW
import lang.HeckeEig

namespace EigG

open FTAChain DetChain LibInt GaussEuclid GaussInt GaussFactor GaussUnique HeckeMult YMChain FiniteRecChain Frobenius LibGcd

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

/-- c(p^j m) = c(p^j) c(m) for odd m prime to p. -/
theorem mul_pow (P : Nat) (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 2 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (j : Nat) :
    cw W ((P + 1 + 1) ^ j * (m + 1)) = (Cyclo4.cyc4 LibInt.intR).mul (cw W ((P + 1 + 1) ^ j)) (cw W (m + 1)) := by
  obtain ⟨a, ha⟩ := HeckeEig.succ_pow (P + 1) j
  obtain ⟨s', t', h'⟩ := HeckeEig.bez_pow (P + 1 + 1) _ s t hst j
  rw [ha] at h'
  rw [ha]
  obtain ⟨km, hkm⟩ := cond_of (P + 1 + 1) u v huv j a ha
  obtain ⟨kn, hkn⟩ := hm
  exact hecke_mult_w W hW a m s' t' km kn h' hkm hkn

/-- **Split p: the Hecke relation at every p^j m.** -/
theorem eigG_split (P : Nat) (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b))
    (u v : Int) (huv : u * Int.ofNat (P + 1 + 1) + v * 2 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (P + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (j : Nat) :
    cw W ((P + 1 + 1) ^ (j + 2) * (m + 1)) = (Cyclo4.cyc4 LibInt.intR).add
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (W (a, b)) (W (a, -b))) (cw W ((P + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (W (a, b)) (W (a, -b))) (cw W ((P + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw W) (P + 1 + 1) (m + 1) (mul_pow P W hW u v huv m s t hst hm) _ _ (HeckePrime.cw_rec P W hW hW1 hp a b hab hπ) j

/-- Inert p = 4r + 3: c(p^(j+2)) = W(−p) c(p^j). -/
theorem inert_rec (r : Nat) (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (j : Nat) :
    cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (j + 2)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero (cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (j + 1))))
      ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).neg (W (HeckeInert.mq r))) (cw W ((2 * (2 * r) + 1 + 1 + 1) ^ j)))) := by
  rcases parity j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show 2 * k + 2 = 2 * (k + 1) by lib_nat, HeckeInert.cw_even r W hq (k + 1), HeckeInert.cw_even r W hq k]
    show W ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (HeckeInert.mq r) k) (HeckeInert.mq r)) = _
    rw [hW]; lib_ring
  · rw [hk, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by lib_nat, HeckeInert.cw_odd r W hq (k + 1), HeckeInert.cw_odd r W hq k]; lib_ring

/-- **Inert p: the Hecke relation at every p^j m.** -/
theorem eigG_inert (r : Nat) (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1))
    (u v : Int) (huv : u * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) + v * 2 = 1) (m : Nat) (s t : Int) (hst : s * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) + t * Int.ofNat (m + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (j : Nat) :
    cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (j + 2) * (m + 1)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).zero (cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (j + 1) * (m + 1))))
      ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).neg (W (HeckeInert.mq r))) (cw W ((2 * (2 * r) + 1 + 1 + 1) ^ j * (m + 1))))) :=
  HeckeEig.lift2 _ (cw W) (2 * (2 * r) + 1 + 1 + 1) (m + 1) (mul_pow (2 * (2 * r) + 1) W hW u v huv m s t hst hm) _ _ (inert_rec r W hW hq) j

end EigG

#print axioms EigG.parity
#print axioms EigG.cond_of
#print axioms EigG.mul_pow
#print axioms EigG.eigG_split
#print axioms EigG.inert_rec
#print axioms EigG.eigG_inert
