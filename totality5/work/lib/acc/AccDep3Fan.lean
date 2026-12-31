import lib.acc.AccDep3BigSq
/-
  lib/acc/AccDep3Fan.lean — T46 shared library, P vs NP cell 5' (round 412, wall W60/depth 3: the trade-off in bottom
  wires). Let w_t be the number of nonzero weights of bottom gate t and W_b = sum_t w_t. Put Bd = the gates with
  w_t > θ. Then (θ+1) |Bd| ≤ W_b (big_cnt) and the squared fan-ins outside Bd are at most θ W_b (sq_small; the
  zeroed weights abG have no nonzero entries on Bd, cx_abG). dep3_fan: if 2 θ W_b ≤ (D+1) n, a depth-3 MOD_6
  circuit (any output map) computing MOD_q has some K with n ≤ 2 (D+1) 6^s (6uK+6u), s = |Bd|, (θ+1) s ≤ W_b, and
  2KJ ≤ 8(12+2Q) W_m + K whenever 8(12+2Q) 2^J ≤ K.
    cx_abG, sq_small, big_cnt, dep3_fan
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Fan
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccIndep (gsum_le' cnt_gsum)
open LibAccDep3Big (abG)
open LibAccDep3BigSq (dep3_bigSq)

/-- gates with more than θ nonzero weights. -/
def Bth (ab : Nat → Nat → Nat) (n θ : Nat) (t : Nat) : Bool := Nat.blt θ (cX (Ns ab t) n)

theorem cx_abG (Bd : Nat → Bool) (ab : Nat → Nat → Nat) (n t : Nat) :
    cX (Ns (abG Bd ab) t) n = cond (Bd t) 0 (cX (Ns ab t) n) := by
  cases h : Bd t with
  | false =>
    show gsum (fun j => LibAccHashCnt.ind (!(Nat.beq (md 6 (cond (Bd t) 0 (ab t j))) 0))) n = _
    rw [h]; rfl
  | true =>
    show gsum (fun j => LibAccHashCnt.ind (!(Nat.beq (md 6 (cond (Bd t) 0 (ab t j))) 0))) n = _
    rw [h]
    exact LibAccZsBlk.gsum_zero' _ n (fun _ _ => rfl)

/-- **Small gates: squared fan-ins ≤ θ W_b.** -/
theorem sq_small (ab : Nat → Nat → Nat) (n θ R : Nat) :
    gsum (fun t => cX (Ns (abG (Bth ab n θ) ab) t) n * cX (Ns (abG (Bth ab n θ) ab) t) n) R
      ≤ θ * gsum (fun t => cX (Ns ab t) n) R := by
  rw [← LibAccHashAvg.gsum_mul]
  apply gsum_le'
  intro t _
  rw [cx_abG]
  show cond (Nat.blt θ (cX (Ns ab t) n)) 0 (cX (Ns ab t) n) * cond (Nat.blt θ (cX (Ns ab t) n)) 0 (cX (Ns ab t) n)
    ≤ θ * cX (Ns ab t) n
  cases h : Nat.blt θ (cX (Ns ab t) n) with
  | true => exact Nat.zero_le _
  | false =>
    show cX (Ns ab t) n * cX (Ns ab t) n ≤ θ * cX (Ns ab t) n
    apply Nat.mul_le_mul_right
    match Nat.lt_or_ge θ (cX (Ns ab t) n) with
    | .inl l => rw [LibAccSignQ.blt_lt l] at h; exact absurd h (fun w => Bool.noConfusion w)
    | .inr g => exact g

/-- **Few big gates:** (θ+1) |Bd| ≤ W_b. -/
theorem big_cnt (ab : Nat → Nat → Nat) (n θ R : Nat) :
    (θ + 1) * cntS (Bth ab n θ) R ≤ gsum (fun t => cX (Ns ab t) n) R := by
  rw [cnt_gsum, ← LibAccHashAvg.gsum_mul]
  apply gsum_le'
  intro t _
  show (θ + 1) * cond (Nat.blt θ (cX (Ns ab t) n)) 1 0 ≤ cX (Ns ab t) n
  cases h : Nat.blt θ (cX (Ns ab t) n) with
  | false => exact Nat.zero_le _
  | true => show (θ + 1) * 1 ≤ _; rw [Nat.mul_one]; exact Nat.le_of_ble_eq_true h

/-- **Depth-3 trade-off in bottom wires.** -/
theorem dep3_fan (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D θ : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hW : 2 * (θ * gsum (fun t => cX (Ns ab t) n) R) ≤ (D + 1) * n)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    (θ + 1) * cntS (Bth ab n θ) R ≤ gsum (fun t => cX (Ns ab t) n) R ∧
    ∃ K, n ≤ 2 * ((D + 1) * (6 ^ cntS (Bth ab n θ) R * (K * (6 * u) + 6 * u))) ∧ ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
      2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K :=
  ⟨big_cnt ab n θ R, dep3_bigSq Q h6 n R r u D ab hb wm hm T (Bth ab n θ) hu0 hu
    (Nat.le_trans (Nat.mul_le_mul_left 2 (sq_small ab n θ R)) hW) hc⟩

end LibAccDep3Fan

#print axioms LibAccDep3Fan.cx_abG
#print axioms LibAccDep3Fan.sq_small
#print axioms LibAccDep3Fan.big_cnt
#print axioms LibAccDep3Fan.dep3_fan
