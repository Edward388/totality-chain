import lib.acc.AccDep3Indep
/-
  lib/acc/AccDep3Avg.lean — T46 shared library, P vs NP cell 5' (round 408, wall W60/depth 3: high-conflict inputs
  fixed to 0). deg j = number of conflicts of input j (AccDep3Indep.cfl). The inputs Y with deg ≤ D are kept, the
  others fixed to 0 (Markov: (D+1) |not Y| ≤ sum of deg, markov); the restricted circuit on |Y| bits has at most D
  conflicts per input (deg_sub, via sum_sel: a sum over the selected inputs selF Y n i equals the sum over Y), so
  AccDep3Indep applies on |Y| bits (dep3_avg): some K has n ≤ (D+1)(6uK+6u) + |not Y| and
  2KJ ≤ 8(12+2Q) W_m + K whenever 8(12+2Q) 2^J ≤ K.
    sum_sel, cnt_compl, markov, deg_sub, dep3_avg
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Avg
open LibMod (md)
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (sel_mem)
open LibAccHashAvg (cX)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccDep3Sub (abX sub_circ)
open LibAccDep3Indep (cfl dep3_indep)
open LibAccIndep (gsum_le')

/-- **Sum over the selected inputs.** -/
theorem sum_sel (Y : Nat → Bool) (f : Nat → Nat) : ∀ n,
    gsum (fun i => f (selF Y n i)) (cntS Y n) = gsum (fun j => cond (Y j) (f j) 0) n
  | 0 => rfl
  | n + 1 => by
    cases hy : Y n with
    | false =>
      show gsum (fun i => f (selF Y (n + 1) i)) (cntS Y n + cond (Y n) 1 0)
        = gsum (fun j => cond (Y j) (f j) 0) n + cond (Y n) (f n) 0
      rw [hy]
      show gsum (fun i => f (cond (Y n && Nat.beq (cntS Y n) i) n (selF Y n i))) (cntS Y n) = _ + 0
      rw [hy]
      exact sum_sel Y f n
    | true =>
      show gsum (fun i => f (selF Y (n + 1) i)) (cntS Y n + cond (Y n) 1 0)
        = gsum (fun j => cond (Y j) (f j) 0) n + cond (Y n) (f n) 0
      rw [hy]
      show gsum (fun i => f (cond (Y n && Nat.beq (cntS Y n) i) n (selF Y n i))) (cntS Y n)
          + f (cond (Y n && Nat.beq (cntS Y n) (cntS Y n)) n (selF Y n (cntS Y n))) = _ + f n
      rw [hy, LibMod.beq_self]
      show _ + f n = _ + f n
      rw [← sum_sel Y f n]
      apply congrArg (· + f n)
      apply gsum_congr
      intro i hi
      show f (cond (Nat.beq (cntS Y n) i) n (selF Y n i)) = f (selF Y n i)
      rw [beq_ne (Nat.ne_of_gt hi)]
      rfl

theorem cnt_compl (Y : Nat → Bool) : ∀ n, cntS Y n + cntS (fun j => !Y j) n = n
  | 0 => rfl
  | n + 1 => by
    show cntS Y n + cond (Y n) 1 0 + (cntS (fun j => !Y j) n + cond (!Y n) 1 0) = n + 1
    have ih := cnt_compl Y n
    cases Y n with
    | true =>
      show cntS Y n + 1 + cntS (fun j => !Y j) n = n + 1
      exact (Nat.add_right_comm _ 1 _).trans (congrArg (· + 1) ih)
    | false =>
      show cntS Y n + (cntS (fun j => !Y j) n + 1) = n + 1
      rw [← Nat.add_assoc, ih]

/-- conflicts of input j. -/
def deg (ab : Nat → Nat → Nat) (R n j : Nat) : Nat := gsum (fun j' => cond (cfl ab R j j') 1 0) n

/-- kept inputs. -/
def Yd (ab : Nat → Nat → Nat) (R n D : Nat) (j : Nat) : Bool := Nat.ble (deg ab R n j) D

/-- **Markov:** few inputs have more than D conflicts. -/
theorem markov (ab : Nat → Nat → Nat) (R n D : Nat) :
    (D + 1) * cntS (fun j => !Yd ab R n D j) n ≤ gsum (fun j => deg ab R n j) n := by
  rw [LibAccIndep.cnt_gsum, ← LibAccHashAvg.gsum_mul]
  apply gsum_le'
  intro j _
  show (D + 1) * cond (!Nat.ble (deg ab R n j) D) 1 0 ≤ deg ab R n j
  cases h : Nat.ble (deg ab R n j) D with
  | true => exact Nat.zero_le _
  | false =>
    show (D + 1) * 1 ≤ _
    rw [Nat.mul_one]
    match Nat.lt_or_ge D (deg ab R n j) with
    | .inl l => exact l
    | .inr g => rw [Nat.ble_eq_true_of_le g] at h; exact absurd h (fun w => Bool.noConfusion w)

/-- **The restricted circuit has at most D conflicts per input.** -/
theorem deg_sub (ab : Nat → Nat → Nat) (R n D i : Nat) (hi : i < cntS (Yd ab R n D) n) :
    gsum (fun i' => cond (cfl (abX (Yd ab R n D) n ab) R i i') 1 0) (cntS (Yd ab R n D) n) ≤ D := by
  have e := sum_sel (Yd ab R n D) (fun j => cond (cfl ab R (selF (Yd ab R n D) n i) j) 1 0) n
  have e' : gsum (fun i' => cond (cfl (abX (Yd ab R n D) n ab) R i i') 1 0) (cntS (Yd ab R n D) n)
      = gsum (fun i' => cond (cfl ab R (selF (Yd ab R n D) n i) (selF (Yd ab R n D) n i')) 1 0) (cntS (Yd ab R n D) n) := rfl
  rw [e', e]
  match sel_mem (Yd ab R n D) n i hi with
  | ⟨_, m2, _⟩ =>
    refine Nat.le_trans (gsum_le' _ (fun j => cond (cfl ab R (selF (Yd ab R n D) n i) j) 1 0) n (fun j _ => by
      cases Yd ab R n D j with
      | true => exact Nat.le_refl _
      | false => exact Nat.zero_le _)) ?_
    exact Nat.le_of_ble_eq_true m2

/-- **Depth-3 bound with the high-conflict inputs fixed to 0.** -/
theorem dep3_avg (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, n ≤ (D + 1) * (K * (6 * u) + 6 * u) + cntS (fun j => !Yd ab R n D j) n ∧
      ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
        2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  match dep3_indep Q h6 (cntS (Yd ab R n D) n) R r u D (abX (Yd ab R n D) n ab) hb wm hm T hu0 hu
      (fun i hi => deg_sub ab R n D i hi) (sub_circ Q n R r ab hb wm hm T (Yd ab R n D) hc) with
  | ⟨K, hK, hJ⟩ =>
    refine ⟨K, ?_, hJ⟩
    have e := cnt_compl (Yd ab R n D) n
    exact Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_right hK _)

end LibAccDep3Avg

#print axioms LibAccDep3Avg.sum_sel
#print axioms LibAccDep3Avg.cnt_compl
#print axioms LibAccDep3Avg.markov
#print axioms LibAccDep3Avg.deg_sub
#print axioms LibAccDep3Avg.dep3_avg
