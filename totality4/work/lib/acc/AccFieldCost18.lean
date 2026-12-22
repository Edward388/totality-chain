/-
  lib/acc/AccFieldCost18.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F18: the copy count
  S = lenS PF that one call of the SYM function needs (AccFieldCost17), computed once in the build as a product of
  list lengths instead of by listing PF. prodNC Vs returns prodN Vs = lenS (prodL' Vs) (prodNC_val) after one count
  step per seed and one multiplication per layer; for the seed lists of a gate list whose primes are at most Q,
      cost ≤ |Gl|·(((Q + 1)^(e+1)·(Q + 1)^(e+1))^t + 1)                                        (prodNC_seeds)
    prodNC, prodNC_val, prodNC_cnt, seed_cnt_mono, prodNC_seeds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost17
import lib.acc.AccC2Size

namespace LibAccFieldCost18
open LibAccProdBad LibAccMixedField LibAccTopMajC LibAccFieldCost13 LibAccSeedD LibAccFieldCost2

/-- the counted product of the layer counts. -/
def prodNC : List (List (List (List Nat))) → Nat × Nat
  | [] => (1, 0)
  | V :: Vs => (cntL V * (prodNC Vs).1, cntL V + 1 + (prodNC Vs).2)

theorem prodNC_fst : ∀ Vs, (prodNC Vs).1 = prodN Vs
  | [] => rfl
  | V :: Vs => by
    show cntL V * (prodNC Vs).1 = cntL V * prodN Vs
    rw [prodNC_fst Vs]

/-- **The value is the copy count.** -/
theorem prodNC_val (Vs : List (List (List (List Nat)))) : (prodNC Vs).1 = LibAccTopOne.lenS (prodL' Vs) := by
  rw [prodNC_fst, LibAccMixedMaj.lenS_cntL, len_prod]

theorem seed_cnt_mono (e B t q Q : Nat) (h : q ≤ Q) :
    cntL (seedD e B t q) ≤ ((Q + 1) ^ (e + 1) * (Q + 1) ^ (e + 1)) ^ t := by
  refine Nat.le_trans (LibAccC2Size.seed_cnt e B t q) ?_
  have h1 := pow_base' (Nat.succ_le_succ h) (e + 1)
  exact pow_base' (Nat.mul_le_mul h1 h1) t

/-- **The cost of the copy count for the seed lists of a gate list.** -/
theorem prodNC_seeds (e B t Q : Nat) : ∀ Gl : GL, AllK Q Gl →
    (prodNC (vecsOf (seedD e B t) Gl)).2 ≤ Gl.length * (((Q + 1) ^ (e + 1) * (Q + 1) ^ (e + 1)) ^ t + 1)
  | [], _ => Nat.zero_le _
  | (_, k, _, _) :: Gl, h => by
    show cntL (seedD e B t k) + 1 + (prodNC (vecsOf (seedD e B t) Gl)).2 ≤
      (Gl.length + 1) * (((Q + 1) ^ (e + 1) * (Q + 1) ^ (e + 1)) ^ t + 1)
    rw [Nat.succ_mul]
    have h1 := Nat.add_le_add_right (seed_cnt_mono e B t k Q h.1) 1
    have h2 := prodNC_seeds e B t Q Gl h.2
    exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq (Nat.add_comm _ _))

end LibAccFieldCost18

#print axioms LibAccFieldCost18.prodNC_fst
#print axioms LibAccFieldCost18.prodNC_val
#print axioms LibAccFieldCost18.seed_cnt_mono
#print axioms LibAccFieldCost18.prodNC_seeds
