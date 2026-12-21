/-
  lib/acc/AccC2Size.lean — T46 shared library, P vs NP cell 3 (connection C2b, for the CompF wrapping in window 5): output
  size bounds of the three inner functions, stated next to their recursion shape.
    symS   (AccSumSym)  symL P K = posL P ++ K copies of negL P: structural recursion on the monomial list P, one
                        repetition loop of K rounds; size bound len_symS (|symS| ≤ lastD · norm (sumP Ps)).
    prodL' (AccProdBad) structural recursion on the layer list, bindL over each layer: prod_le
                        #prodL' Vs ≤ (Σ_l #V_l)^(#layers) (polynomial for a fixed number of layers), entries of length #layers.
    seedD  (AccSeedD)   no recursion of its own (two decision tests, then one tupL of depth t over pairs of field
                        elements): seed_cnt #seedD e B t q ≤ ((q+1)^(e+1) · (q+1)^(e+1))^t.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedD

namespace LibAccC2Size
open LibAccProdBad LibAccSeedD LibAccMixedSeeds

theorem pow_le_base {a b : Nat} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pow_le_base h n) h

/-- total number of tuples over all layers. -/
def sumN : List (List (List (List Nat))) → Nat
  | [] => 0
  | V :: Vs => cntL V + sumN Vs

/-- **Product size.** -/
theorem prod_le : ∀ Vs : List (List (List (List Nat))), prodN Vs ≤ sumN Vs ^ Vs.length
  | [] => Nat.le_refl 1
  | V :: Vs => by
    show cntL V * prodN Vs ≤ (cntL V + sumN Vs) ^ (Vs.length + 1)
    have h1 : prodN Vs ≤ (cntL V + sumN Vs) ^ Vs.length :=
      Nat.le_trans (prod_le Vs) (pow_le_base (Nat.le_add_left _ _) _)
    have h2 : cntL V ≤ cntL V + sumN Vs := Nat.le_add_right _ _
    refine Nat.le_trans (Nat.mul_le_mul h2 h1) (Nat.le_of_eq ?_)
    show (cntL V + sumN Vs) * (cntL V + sumN Vs) ^ Vs.length = (cntL V + sumN Vs) ^ Vs.length * (cntL V + sumN Vs)
    exact Nat.mul_comm _ _

theorem prod_cnt_le (Vs : List (List (List (List Nat)))) : cntL (prodL' Vs) ≤ sumN Vs ^ Vs.length := by
  rw [len_prod]; exact prod_le Vs

/-- **Seed list size.** -/
theorem seed_cnt (e B t q : Nat) : cntL (seedD e B t q) ≤ ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) ^ t := by
  unfold seedD
  cases h1 : Nat.decLe 1 q with
  | isFalse _ => exact Nat.zero_le _
  | isTrue hq =>
    cases he : Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => exact Nat.zero_le _
    | isTrue hpe => exact Nat.le_of_eq (seedF_ok e B t q hq (pr_of q hq hpe)).2.1

end LibAccC2Size

#print axioms LibAccC2Size.pow_le_base
#print axioms LibAccC2Size.prod_le
#print axioms LibAccC2Size.prod_cnt_le
#print axioms LibAccC2Size.seed_cnt
