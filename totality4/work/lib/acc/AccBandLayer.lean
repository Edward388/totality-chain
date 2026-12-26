/-
  lib/acc/AccBandLayer.lean — T46 shared library, P vs NP cell 5' (round 1062, one layer's light band).
  For a layer whose gate reaches pre are fixed (the lower thresholds already chosen), the band reaches over the
  bands (D (k+1), D k] of a non-increasing sequence add up to at most the layer's total reach (bandv, band_one',
  bandT_sum), so one of M bands has M (band reach) <= layer reach (band_layer; decidable search). This is the
  per-layer pigeonhole used when the thresholds of a depth-d circuit are chosen layer by layer from the bottom.
    bandv, band_one', bandT_sum, band_layer
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepDBand
import lib.acc.AccW60d3or
namespace LibAccBandLayer
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le gsum_mul)
open LibAccHashSum (gsum_swap)
open LibAccFailDT (bandT)
open LibAccW60d3or (band_one band_pick)

theorem bandv (lo hi d : Nat) : cond (!(Nat.blt hi d) && Nat.blt lo d) d 0 = d * ind (Nat.blt lo d && Nat.ble d hi) := by
  cases e1 : Nat.blt hi d
  · have b : Nat.ble d hi = true := by
      match Nat.lt_or_ge hi d with
      | .inl l =>
        have q : Nat.blt hi d = true := Nat.ble_eq_true_of_le l
        rw [q] at e1; exact Bool.noConfusion e1
      | .inr g => exact Nat.ble_eq_true_of_le g
    rw [b]
    cases Nat.blt lo d
    · show 0 = d * 0; rw [Nat.mul_zero]
    · show d = d * 1; rw [Nat.mul_one]
  · have b : Nat.ble d hi = false := by
      cases e3 : Nat.ble d hi with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e3) (Nat.not_le_of_gt (Nat.le_of_ble_eq_true e1))
    rw [b]
    cases Nat.blt lo d <;> (show 0 = d * 0; rw [Nat.mul_zero])

theorem band_one' (D : Nat → Nat) (hD : ∀ k, D (k + 1) ≤ D k) (d : Nat) (M : Nat) :
    gsum (fun k => ind (Nat.blt (D (k + 1)) d && Nat.ble d (D k))) M ≤ 1 := by
  refine Nat.le_trans (band_one D hD d M) ?_
  cases Nat.blt (D M) d <;> decide

/-- **Bands of one layer share its reach:** over the bands (D (k+1), D k] of a non-increasing sequence, the band
    reach of the first m gates of a layer sums to at most the layer's total reach. -/
theorem bandT_sum (n m : Nat) (pre : Nat → Nat → Bool) (D : Nat → Nat) (hD : ∀ k, D (k + 1) ≤ D k) (M : Nat) :
    gsum (fun k => gsum (fun i => cond (bandT n m (D (k + 1)) (D k) pre i) (cX (pre i) n) 0) m) M ≤
      gsum (fun i => cX (pre i) n) m := by
  rw [gsum_swap]
  refine gsum_le _ _ m (fun i hi => ?_)
  have e : ∀ k, cond (bandT n m (D (k + 1)) (D k) pre i) (cX (pre i) n) 0 =
      cX (pre i) n * ind (Nat.blt (D (k + 1)) (cX (pre i) n) && Nat.ble (cX (pre i) n) (D k)) := fun k => by
    show cond (Nat.blt i m && !(Nat.blt (D k) (cX (pre i) n)) && Nat.blt (D (k + 1)) (cX (pre i) n)) _ 0 = _
    rw [LibAccSignQ.blt_lt hi, Bool.true_and]
    exact bandv _ _ _
  rw [gsum_congr _ _ M (fun k _ => e k), gsum_mul]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (band_one' D hD (cX (pre i) n) M)) (Nat.le_of_eq (Nat.mul_one _))

/-- **One layer's light band:** among M >= 1 bands some band k has M (band reach) <= layer reach. -/
theorem band_layer (n m : Nat) (pre : Nat → Nat → Bool) (D : Nat → Nat) (hD : ∀ k, D (k + 1) ≤ D k) (M : Nat)
    (hM : 0 < M) : ∃ k, k < M ∧ M * gsum (fun i => cond (bandT n m (D (k + 1)) (D k) pre i) (cX (pre i) n) 0) m ≤
      gsum (fun i => cX (pre i) n) m :=
  band_pick _ _ M hM (bandT_sum n m pre D hD M)

end LibAccBandLayer

#print axioms LibAccBandLayer.bandv
#print axioms LibAccBandLayer.band_one'
#print axioms LibAccBandLayer.bandT_sum
#print axioms LibAccBandLayer.band_layer
