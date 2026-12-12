/-
  lang/HeckeInertW — T50, cycle 596: **Hecke characters of ℚ(i) at inert primes q = 4r + 3**, every weight W:
    c_W(q^(2j)) = W((−q)^j),   c_W(q^(2j+1)) = 0,
  and for multiplicative W with W(1) = 1: c_W(q^(2j)) = W(−q)^j (W(α) = α^k: (−q)^(kj)).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.HeckePrimeW
import lang.HeckeInert

namespace HeckeInert

open FTAChain DetChain LibInt GaussEuclid GaussInt GaussFactor GaussUnique HeckeMult YMChain FiniteRecChain Frobenius LibGcd

variable (r : Nat)

theorem cw_even (W : Int × Int → Int × Int) (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (j : Nat) :
    cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) = W (pw (Cyclo4.cyc4 LibInt.intR) (mq r) j) := by
  have hI : ∀ z, I ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) z = delta (Cyclo4.cyc4 LibInt.intR) z (pw (Cyclo4.cyc4 LibInt.intR) (mq r) j) := fun z => by
    by_cases hz : PD ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) z
    · rw [I_pos _ _ hz]
      match inert_all r hq _ z hz.2 hz.1 with
      | ⟨j', hj, hz'⟩ =>
        have e : j' = j := (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) hj).symm
        unfold delta; rw [ite_pos' _ _ (by rw [hz', e])]
    · rw [I_neg _ _ hz]
      unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact mq_PD r j))]
  unfold cw
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by rw [hI z])]
  have hb := abs_le _ _ (mq_PD r j).1
  exact pick_box (Cyclo4.cyc4 LibInt.intR) (fun z => W z) _ _ hb.1 hb.2

theorem cw_odd (W : Int × Int → Int × Int) (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (j : Nat) :
    cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j + 1)) = (Cyclo4.cyc4 LibInt.intR).zero := by
  have hI : ∀ z, (Cyclo4.cyc4 LibInt.intR).mul (I ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j + 1)) z) (W z) = (Cyclo4.cyc4 LibInt.intR).zero := fun z => by
    by_cases hz : PD ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j + 1)) z
    · exfalso
      match inert_all r hq _ z hz.2 hz.1 with
      | ⟨j', hj, _⟩ => exact GaussInt.int_odd_ne_even (Int.ofNat j) (Int.ofNat j') (congrArg Int.ofNat hj)
    · rw [I_neg _ _ hz]; lib_ring
  unfold cw
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hI]
  exact HeckePrime.zsumR (Cyclo4.cyc4 LibInt.intR) _

theorem cw_even' (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one)
    (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (j : Nat) :
    cw W ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) = pw (Cyclo4.cyc4 LibInt.intR) (W (mq r)) j := by
  rw [cw_even r W hq j, HeckePrime.W_pow W hW hW1]

end HeckeInert

#print axioms HeckeInert.cw_even
#print axioms HeckeInert.cw_odd
#print axioms HeckeInert.cw_even'
