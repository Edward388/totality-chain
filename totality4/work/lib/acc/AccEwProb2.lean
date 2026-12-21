/-
  lib/acc/AccEwProb2.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5g: AccEwProb.prob_hit with split
  error budgets. Only the pointwise error E1 on the low-weight words has to be tiny (2·|lw ell D|·E1 ≤ |Ps|, so below
  2^(−(D+1)) by prob_wall); over the rest of the cube an average error E2 with 8·E2 < |Ps| is enough.
    prob_hit2      the split form
    avg_of_pt      a pointwise bound E gives the average bound (so prob_hit2 contains prob_hit)
  Consequence recorded in A3EW_SURVEY 9: an approximation must be very accurate exactly on the inputs of Hamming
  weight at most D and only roughly accurate elsewhere — the next attack restricts the circuit to low-weight inputs.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwProb

namespace LibAccEwProb2
open LibAccSmallBias LibAccFqRounds LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwSZ LibAccEwLowWt LibAccEwMulti LibAccEwProb

/-- **Split budgets: pointwise error E1 on the low-weight words, average error E2 over the cube.** -/
theorem prob_hit2 (ell D E E1 : Nat) (C : List Bool → Bool) (Ps : List (List Bool → Bool))
    (hdeg : AllQ (fun P => DegB ell D P) Ps)
    (hpt : ∀ x : List Bool, x.length = ell → sumS (fun P => bv (dis C P x)) Ps ≤ E1)
    (hsum : sumS (fun x => sumS (fun P => bv (dis C P x)) Ps) (cube ell) ≤ 2 ^ ell * E)
    (h8 : 8 * E < Ps.length) (h2 : 2 * ((lw ell D).length * E1) ≤ Ps.length)
    (hd : Dense C ell) : anyB C (lw ell D) = true := by
  cases hC : anyB C (lw ell D) with
  | true => rfl
  | false =>
    exfalso
    -- the number A of P agreeing with C on lw
    have hA : Ps.length ≤ sumS (fun P => bv (agB C (lw ell D) P)) Ps + (lw ell D).length * E1 := by
      have s1 : sumS (fun _ => 1) Ps = sumS (fun P => bv (agB C (lw ell D) P)) Ps + sumS (fun P => bv (!agB C (lw ell D) P)) Ps := by
        rw [← sumS_add']; exact sumS_congr (fun P => one_split _) Ps
      have s2 : sumS (fun P => bv (!agB C (lw ell D) P)) Ps ≤ sumS (fun P => sumS (fun w => bv (dis C P w)) (lw ell D)) Ps :=
        sumS_le (fun P => by
          show bv (!!anyB (dis C P) (lw ell D)) ≤ _
          have t := bv_any_le (dis C P) (lw ell D)
          revert t; cases anyB (dis C P) (lw ell D) <;> intro t <;> exact t) Ps
      have s3 : sumS (fun P => sumS (fun w => bv (dis C P w)) (lw ell D)) Ps ≤ (lw ell D).length * E1 := by
        rw [← swap_sum (fun w P => bv (dis C P w))]
        refine Nat.le_trans (sum_le_all ell E1 _ hpt _ (lw_all ell D)) (Nat.le_of_eq ?_)
        rw [sumS_const, len_sum]
      rw [← len_sum Ps, s1]
      exact Nat.add_le_add_left (Nat.le_trans s2 s3) _
    -- total disagreement over the cube
    have hT : sumS (fun P => sumS (fun x => bv (dis C P x)) (cube ell)) Ps ≤ 2 ^ ell * E := by
      rw [← swap_sum (fun x P => bv (dis C P x))]
      exact hsum
    have hL : ∀ Ps' : List (List Bool → Bool), AllQ (fun P => DegB ell D P) Ps' →
        sumS (fun P => bv (agB C (lw ell D) P)) Ps' * cntT C (cube ell) ≤
          sumS (fun P => sumS (fun x => bv (dis C P x)) (cube ell)) Ps' := by
      intro Ps' hd'
      induction Ps' with
      | nil => exact Nat.le_of_eq (Nat.zero_mul _)
      | cons P Ps' ih =>
        show (bv (agB C (lw ell D) P) + sumS _ Ps') * cntT C (cube ell) ≤ sumS (fun x => bv (dis C P x)) (cube ell) + sumS _ Ps'
        have e : ∀ a b K : Nat, (a + b) * K = a * K + b * K := fun a b K => by lib_nat
        rw [e]
        refine Nat.add_le_add ?_ (ih hd'.2)
        cases ha : agB C (lw ell D) P with
        | false => show 0 * _ ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
        | true =>
          have hn : anyB (dis C P) (lw ell D) = false := by
            have : (!anyB (dis C P) (lw ell D)) = true := ha
            revert this; cases anyB (dis C P) (lw ell D) <;> intro t
            · rfl
            · exact Bool.noConfusion t
          have hPl := false_on C P _ hn hC
          have hPc : anyB P (cube ell) = false := by
            cases hq : anyB P (cube ell) with
            | false => rfl
            | true => rw [lowwt_hit ell D P hd'.1 hq] at hPl; exact Bool.noConfusion hPl
          rw [dis_sum_false C P _ hPc, ← cnt_bridge]
          exact Nat.le_of_eq (Nat.one_mul _)
    have hAC := Nat.le_trans (hL Ps hdeg) hT
    have hP0 : 0 < 2 ^ ell := Nat.lt_of_lt_of_le Nat.zero_lt_one (LibAccEwParam.one_le_pow 2 (Nat.le_succ 1) ell)
    generalize sumS (fun P => bv (agB C (lw ell D) P)) Ps = A at hA hAC
    generalize (lw ell D).length * E1 = mE at hA h2
    have hd' : 2 ^ ell ≤ 4 * cntT C (cube ell) := hd
    generalize cntT C (cube ell) = K at hAC hd'
    generalize Ps.length = N at hA h2 h8
    generalize 2 ^ ell = P at hT hAC hd' hP0
    have hN : N ≤ 2 * A := by
      have t1 : N + N ≤ (A + mE) + (A + mE) := Nat.add_le_add hA hA
      have t2 : (A + mE) + (A + mE) = 2 * A + 2 * mE := by lib_nat
      have t3 : 2 * A + 2 * mE ≤ 2 * A + N := Nat.add_le_add_left h2 _
      exact LibAccEwGreedy.le_of_add_r N (Nat.le_trans t1 (Nat.le_trans (Nat.le_of_eq t2) t3))
    have c1 : N * P ≤ 2 * A * (4 * K) := Nat.mul_le_mul hN hd'
    have c2 : 2 * A * (4 * K) = 8 * (A * K) := by lib_nat
    have c3 : 8 * (A * K) ≤ 8 * (P * E) := Nat.mul_le_mul_left 8 hAC
    have c4 : 8 * (P * E) < N * P := by
      have : 8 * E * P < N * P := Nat.mul_lt_mul_of_pos_right h8 hP0
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by lib_nat)) this
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans c1 (Nat.le_trans (Nat.le_of_eq c2) c3)) c4)

/-- **A pointwise bound gives the average bound.** -/
theorem avg_of_pt (ell E : Nat) (C : List Bool → Bool) (Ps : List (List Bool → Bool))
    (hpt : ∀ x : List Bool, x.length = ell → sumS (fun P => bv (dis C P x)) Ps ≤ E) :
    sumS (fun x => sumS (fun P => bv (dis C P x)) Ps) (cube ell) ≤ 2 ^ ell * E := by
  refine Nat.le_trans (sum_le_all ell E _ hpt _ (LibAccEwAvg.all_cube ell)) (Nat.le_of_eq ?_)
  rw [sumS_const, len_sum, LibAccEwAvg.len_cube]

end LibAccEwProb2

#print axioms LibAccEwProb2.prob_hit2
#print axioms LibAccEwProb2.avg_of_pt
