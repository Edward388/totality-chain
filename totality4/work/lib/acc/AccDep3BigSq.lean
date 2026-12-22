import lib.acc.AccDep3Big
import lib.acc.AccDep3Sq
/-
  lib/acc/AccDep3BigSq.lean — T46 shared library, P vs NP cell 5' (round 411, wall W60/depth 3: the mixed trade-off).
  Inputs with more than D conflicts through the gates outside Bd are fixed to 0 (AccDep3Avg on the zeroed weights
  abG Bd ab), and AccDep3Big runs on the rest. With the conflicts paid by the squared fan-ins of the gates outside
  Bd (AccDep3Sq.deg_sum): if 2 sum_{t not in Bd} w_t^2 ≤ (D+1) n, a depth-3 MOD_6 circuit (any output map)
  computing MOD_q has some K with n ≤ 2 (D+1) 6^s (6uK+6u), s = |Bd|, and 2KJ ≤ 8(12+2Q) W_m + K whenever
  8(12+2Q) 2^J ≤ K (dep3_bigSq).
    half_ok, dep3_bigAvg, dep3_bigSq
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3BigSq
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccDep3Sub (abX sub_circ)
open LibAccDep3Avg (Yd cnt_compl markov deg_sub)
open LibAccDep3Sq (deg_sum add_cancel_r)
open LibAccDep3Big (abG dep3_indepB)

theorem half_ok (n A y : Nat) (h1 : n ≤ A + y) (h2 : 2 * y ≤ n) : n ≤ 2 * A := by
  have h3 : n + n ≤ (A + A) + n := by
    have : n + n ≤ (A + y) + (A + y) := Nat.add_le_add h1 h1
    refine Nat.le_trans this (Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_left h2 (A + A)))
    generalize A = a
    lib_nat
  refine Nat.le_trans (add_cancel_r n (A + A) n h3) (Nat.le_of_eq ?_)
  generalize A = a
  lib_nat

/-- **Mixed bound with the high-conflict inputs fixed to 0.** -/
theorem dep3_bigAvg (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, n ≤ (D + 1) * (6 ^ cntS Bd R * (K * (6 * u) + 6 * u)) + cntS (fun j => !Yd (abG Bd ab) R n D j) n ∧
      ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
        2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  match dep3_indepB Q h6 (cntS (Yd (abG Bd ab) R n D) n) R r u D (abX (Yd (abG Bd ab) R n D) n ab) hb wm hm T Bd
      hu0 hu (fun i hi => deg_sub (abG Bd ab) R n D i hi)
      (sub_circ Q n R r ab hb wm hm T (Yd (abG Bd ab) R n D) hc) with
  | ⟨K, hK, hJ⟩ =>
    refine ⟨K, ?_, hJ⟩
    have e := cnt_compl (Yd (abG Bd ab) R n D) n
    exact Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_right hK _)

/-- **Depth-3 trade-off: s arbitrary bottom gates, squared fan-ins of the rest, middle wires.** -/
theorem dep3_bigSq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hW : 2 * gsum (fun t => cX (Ns (abG Bd ab) t) n * cX (Ns (abG Bd ab) t) n) R ≤ (D + 1) * n)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, n ≤ 2 * ((D + 1) * (6 ^ cntS Bd R * (K * (6 * u) + 6 * u))) ∧ ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
      2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  match dep3_bigAvg Q h6 n R r u D ab hb wm hm T Bd hu0 hu hc with
  | ⟨K, hK, hJ⟩ =>
    refine ⟨K, half_ok n _ _ hK ?_, hJ⟩
    have hm := markov (abG Bd ab) R n D
    have hd := deg_sum (abG Bd ab) R n
    have hY : (D + 1) * (2 * cntS (fun j => !Yd (abG Bd ab) R n D j) n) ≤ (D + 1) * n := by
      have e : (D + 1) * (2 * cntS (fun j => !Yd (abG Bd ab) R n D j) n)
          = 2 * ((D + 1) * cntS (fun j => !Yd (abG Bd ab) R n D j) n) := by
        generalize cntS (fun j => !Yd (abG Bd ab) R n D j) n = y
        lib_nat
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hm hd)) hW
    exact Nat.le_of_mul_le_mul_left hY (Nat.succ_pos D)

end LibAccDep3BigSq

#print axioms LibAccDep3BigSq.half_ok
#print axioms LibAccDep3BigSq.dep3_bigAvg
#print axioms LibAccDep3BigSq.dep3_bigSq
