/-
  lib/acc/AccFieldCost15.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F15: the trial-division
  factorization facD and the prime list psUp facF M in the counted model (one arithmetic operation or comparison costs
  1; the least prime factor lpk m is a search over m candidates, the valuation vexp q m a search over m + 1 exponents,
  each computing one power by at most m + 2 multiplications). With stepF m = m + (m + 1)(m + 3) + 2,
      facCost fuel m ≤ fuel·stepF m                                                            (facCost_le)
      psCost M ≤ M·((M + 1)·stepF M + 1)                                                        (psCost_le)
  since each trial-division step works on a divisor of m.
    dv_le', stepF, stepF_mono, facCost, facCost_le, psCost, psCost_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost14

namespace LibAccFieldCost15
open LibAccFactorD LibMod

theorem dv_le' (d a : Nat) (hd : 1 ≤ d) : dv d a ≤ a := by
  have s := spec d a
  have h1 : dv d a ≤ d * dv d a := Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hd)
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (md d a)) (Nat.le_of_eq s.symm))

/-- the cost of one trial-division step on m. -/
def stepF (m : Nat) : Nat := m + (m + 1) * (m + 3) + 2

theorem stepF_mono {a b : Nat} (h : a ≤ b) : stepF a ≤ stepF b := by
  unfold stepF
  exact Nat.add_le_add_right (Nat.add_le_add h (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.add_le_add_right h 3))) 2

/-- the counted trial division (mirrors facD). -/
def facCost : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => match Nat.blt m 2 with
    | true => 1
    | false => stepF m + facCost fuel (dv ((lpk m + 2) ^ vexp (lpk m + 2) m) m)

theorem facCost_le : ∀ fuel m, facCost fuel m ≤ fuel * stepF m
  | 0, _ => Nat.zero_le _
  | fuel + 1, m => by
    unfold facCost
    cases Nat.blt m 2 with
    | true =>
      show 1 ≤ (fuel + 1) * stepF m
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) (Nat.le_add_left _ _)
    | false =>
      show stepF m + facCost fuel (dv ((lpk m + 2) ^ vexp (lpk m + 2) m) m) ≤ (fuel + 1) * stepF m
      have hd : dv ((lpk m + 2) ^ vexp (lpk m + 2) m) m ≤ m :=
        dv_le' _ m (LibAccFieldCost2.pow_pos1 _ (Nat.le_add_left 1 _) _)
      have ih := facCost_le fuel (dv ((lpk m + 2) ^ vexp (lpk m + 2) m) m)
      have h2 := Nat.le_trans ih (Nat.mul_le_mul_left fuel (stepF_mono hd))
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.le_of_eq (Nat.add_comm _ _))

/-- the counted prime list psUp facF M (facF m = facD m m, plus 1 per list step). -/
def psCost : Nat → Nat
  | 0 => 0
  | M + 1 => facCost (M + 1) (M + 1) + (M + 1) + psCost M

theorem psCost_le : ∀ M, psCost M ≤ M * ((M + 1) * stepF M + 1)
  | 0 => Nat.zero_le _
  | M + 1 => by
    show facCost (M + 1) (M + 1) + (M + 1) + psCost M ≤ (M + 1) * ((M + 1 + 1) * stepF (M + 1) + 1)
    have h1 := facCost_le (M + 1) (M + 1)
    have ih := psCost_le M
    have h3 : M * ((M + 1) * stepF M + 1) ≤ M * ((M + 1 + 1) * stepF (M + 1) + 1) :=
      Nat.mul_le_mul_left M (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) (stepF_mono (Nat.le_succ M))) 1)
    have h4 : M + 1 ≤ stepF (M + 1) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2)
    have e : (M + 1) * ((M + 1 + 1) * stepF (M + 1) + 1) =
        ((M + 1) * stepF (M + 1) + stepF (M + 1) + 1) + M * ((M + 1 + 1) * stepF (M + 1) + 1) := by
      generalize stepF (M + 1) = s; lib_nat
    rw [e]
    refine Nat.add_le_add ?_ (Nat.le_trans ih h3)
    have h5 : M + 1 ≤ stepF (M + 1) + 1 := Nat.le_trans h4 (Nat.le_succ _)
    exact Nat.le_trans (Nat.add_le_add h1 h5) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)

end LibAccFieldCost15

#print axioms LibAccFieldCost15.dv_le'
#print axioms LibAccFieldCost15.stepF_mono
#print axioms LibAccFieldCost15.facCost_le
#print axioms LibAccFieldCost15.psCost_le
