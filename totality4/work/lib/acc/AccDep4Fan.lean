import lib.acc.AccDep4Indep
import lib.acc.AccDep3Fan
/-
  lib/acc/AccDep4Fan.lean — T46 shared library, P vs NP cell 5' (round 416, wall W60: depth-4 trade-off in wires).
  As for depth 3 (AccDep3BigSq, AccDep3Fan): inputs with more than D0 conflicts through the bottom gates outside Bd
  are fixed to 0 (Markov), and Bd = the bottom gates with more than θ0 nonzero weights. dep4_fan: if
  2 θ0 W_b ≤ (D0+1) n, then (θ0+1)|Bd| ≤ W_b and there is K0 with n ≤ 2 (D0+1) 6^{|Bd|} (6uK0+6u) such that,
  whenever 2θW_m1 ≤ (D+1)K0, some s' ≤ W_m1/(θ+1) and K' have K0 ≤ 2(D+1) 6^{s'} (6uK'+6u) and
  2K'J ≤ 8(12+2Q) W_m2 + K' for all J with 8(12+2Q) 2^J ≤ K'.
    dep4_bigAvg, dep4_fan
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep4Fan
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Wire (Nm)
open LibAccDep3Sub (abX)
open LibAccDep3Avg (Yd cnt_compl markov deg_sub)
open LibAccDep3Sq (deg_sum)
open LibAccDep3Big (abG)
open LibAccDep3BigSq (half_ok)
open LibAccDep3Fan (Bth sq_small big_cnt)
open LibAccDep4Red (m4v)
open LibAccDep4Pred (sub_circ4)
open LibAccDep4Indep (dep4_indepB)

/-- **Depth 4 with the high-conflict inputs fixed to 0.** -/
theorem dep4_bigAvg (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R R1 r u D0 D θ : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K0, n ≤ (D0 + 1) * (6 ^ cntS Bd R * (K0 * (6 * u) + 6 * u)) + cntS (fun j => !Yd (abG Bd ab) R n D0 j) n ∧
      (2 * (θ * gsum (fun i1 => cX (Nm (wm i1)) R) R1) ≤ (D + 1) * K0 →
        ∃ s', (θ + 1) * s' ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 ∧
          ∃ K', K0 ≤ 2 * ((D + 1) * (6 ^ s' * (K' * (6 * u) + 6 * u))) ∧
            ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K' →
              2 * K' * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm2 i)) R1) r + K') := by
  match dep4_indepB Q h6 (cntS (Yd (abG Bd ab) R n D0) n) R R1 r u D0 D θ (abX (Yd (abG Bd ab) R n D0) n ab)
      hb wm hm wm2 hm2 T Bd hu0 hu (fun i hi => deg_sub (abG Bd ab) R n D0 i hi)
      (sub_circ4 Q n R R1 r ab hb wm hm wm2 hm2 T (Yd (abG Bd ab) R n D0) hc) with
  | ⟨K0, hK, hJ⟩ =>
    refine ⟨K0, ?_, hJ⟩
    have e := cnt_compl (Yd (abG Bd ab) R n D0) n
    exact Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_right hK _)

/-- **Depth-4 trade-off in wires.** -/
theorem dep4_fan (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R R1 r u D0 θ0 D θ : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat)
    (T : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hW0 : 2 * (θ0 * gsum (fun t => cX (Ns ab t) n) R) ≤ (D0 + 1) * n)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    (θ0 + 1) * cntS (Bth ab n θ0) R ≤ gsum (fun t => cX (Ns ab t) n) R ∧
    ∃ K0, n ≤ 2 * ((D0 + 1) * (6 ^ cntS (Bth ab n θ0) R * (K0 * (6 * u) + 6 * u))) ∧
      (2 * (θ * gsum (fun i1 => cX (Nm (wm i1)) R) R1) ≤ (D + 1) * K0 →
        ∃ s', (θ + 1) * s' ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 ∧
          ∃ K', K0 ≤ 2 * ((D + 1) * (6 ^ s' * (K' * (6 * u) + 6 * u))) ∧
            ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K' →
              2 * K' * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm2 i)) R1) r + K') := by
  refine ⟨big_cnt ab n θ0 R, ?_⟩
  match dep4_bigAvg Q h6 n R R1 r u D0 D θ ab hb wm hm wm2 hm2 T (Bth ab n θ0) hu0 hu hc with
  | ⟨K0, hK, hJ⟩ =>
    refine ⟨K0, half_ok n _ _ hK ?_, hJ⟩
    have hm := markov (abG (Bth ab n θ0) ab) R n D0
    have hd := deg_sum (abG (Bth ab n θ0) ab) R n
    have hW := Nat.le_trans (Nat.mul_le_mul_left 2 (sq_small ab n θ0 R)) hW0
    have hY : (D0 + 1) * (2 * cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n) ≤ (D0 + 1) * n := by
      have e : (D0 + 1) * (2 * cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n)
          = 2 * ((D0 + 1) * cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n) := by
        generalize cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n = y
        lib_nat
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hm hd)) hW
    exact Nat.le_of_mul_le_mul_left hY (Nat.succ_pos D0)

end LibAccDep4Fan

#print axioms LibAccDep4Fan.dep4_bigAvg
#print axioms LibAccDep4Fan.dep4_fan
