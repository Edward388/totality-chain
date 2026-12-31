/-
  hodge/OvlCum.lean — HODGE goal HC-T1d-2c-8c2c-1 (toward the coordinates of a staircase point as overlaps): for a
  list w of nonnegative weights with cumulative sums U k = w_0 + .. + w_{k-1} (hodge/CumLip.cum), max and min of two
  cumulative sums are the cumulative sums at the larger and smaller index, and the overlap of two cumulative
  intervals is 0 when they meet in no index and is the weight w_j when they meet exactly in the index j:
    cum_step, cum_mono    U k <= U (k + d)
    eq_of_le2             antisymmetry of <= on Q
    max_r, max_l          maxQ (U a) (U c) is U c for a <= c and U a for c <= a
    min_l, min_r          minQ (U b) (U d) is U b for b <= d and U d for d <= b
    ovl_none              maxQ 0 (U hi - U lo) = 0 for hi <= lo
    ovl_single            maxQ 0 (U (j + 1) - U j) = w_j
  Lean 4 core plus hodge/CumLip, hodge/BleOf, hodge/NegKernel, lib/RatField. Proofs by hand.
-/
import hodge.CumLip
import hodge.BleOf
import hodge.NegKernel
import lib.RatField

namespace OvlCum
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Nonnegative weights. -/
def NNW (w : List Q) : Prop := ∀ i, ratPos.nn (nthD w i zeroQ)

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem zero_nn : ratPos.nn ratR.zero := nn_eq _ (M ratR.zero ratR.zero) (by lib_ring) (ratPos.nn_sq ratR.zero)

/-- One more weight does not decrease the cumulative sum. -/
theorem cum_step (w : List Q) (hw : NNW w) (k : Nat) : ratPos.nn (A (cum w (k + 1)) (N (cum w k))) :=
  nn_eq _ (nthD w k zeroQ) (by show A (A (cum w k) (nthD w k zeroQ)) (N (cum w k)) = _; lib_ring) (hw k)

/-- **Cumulative sums are monotone.** -/
theorem cum_mono (w : List Q) (hw : NNW w) (k : Nat) : ∀ d : Nat, ratPos.nn (A (cum w (k + d)) (N (cum w k)))
  | 0 => nn_eq _ ratR.zero (by show A (cum w k) (N (cum w k)) = _; lib_ring) zero_nn
  | d + 1 => nn_eq _ (A (A (cum w (k + d + 1)) (N (cum w (k + d)))) (A (cum w (k + d)) (N (cum w k))))
      (by show A (cum w (k + d + 1)) (N (cum w k)) = _; lib_ring)
      (ratPos.nn_add _ _ (cum_step w hw (k + d)) (cum_mono w hw k d))

theorem mono_le (w : List Q) (hw : NNW w) {a c : Nat} (h : a ≤ c) : ratPos.nn (A (cum w c) (N (cum w a))) := by
  obtain ⟨d, hd⟩ := NegKernel.le_ex h
  rw [hd]
  exact cum_mono w hw a d

/-- **Antisymmetry.** -/
theorem eq_of_le2 (x y : Q) (h1 : ratPos.nn (A y (N x))) (h2 : ratPos.nn (A x (N y))) : x = y := by
  have z : A x (N y) = ratR.zero := rat_antisymm _ h2 (nn_eq _ _ (by lib_ring) h1)
  have e : x = A (A x (N y)) y := by lib_ring
  rw [e, z]
  lib_ring

theorem max_r (w : List Q) (hw : NNW w) (a c : Nat) (h : a ≤ c) : maxQ (cum w a) (cum w c) = cum w c := by
  show cond (bleQ (cum w a) (cum w c)) (cum w c) (cum w a) = cum w c
  rw [BleOf.ble_of_nn _ _ (mono_le w hw h)]
  rfl

theorem max_l (w : List Q) (hw : NNW w) (a c : Nat) (h : c ≤ a) : maxQ (cum w a) (cum w c) = cum w a := by
  show cond (bleQ (cum w a) (cum w c)) (cum w c) (cum w a) = cum w a
  cases BleOf.ble_cases (cum w a) (cum w c) with
  | inl hb =>
    rw [hb.1]
    exact eq_of_le2 _ _ (mono_le w hw h) hb.2
  | inr hb =>
    rw [hb.1]
    rfl

theorem min_l (w : List Q) (hw : NNW w) (b d : Nat) (h : b ≤ d) : minQ (cum w b) (cum w d) = cum w b := by
  show cond (bleQ (cum w b) (cum w d)) (cum w b) (cum w d) = cum w b
  rw [BleOf.ble_of_nn _ _ (mono_le w hw h)]
  rfl

theorem min_r (w : List Q) (hw : NNW w) (b d : Nat) (h : d ≤ b) : minQ (cum w b) (cum w d) = cum w d := by
  show cond (bleQ (cum w b) (cum w d)) (cum w b) (cum w d) = cum w d
  cases BleOf.ble_cases (cum w b) (cum w d) with
  | inl hb =>
    rw [hb.1]
    exact eq_of_le2 _ _ hb.2 (mono_le w hw h)
  | inr hb =>
    rw [hb.1]
    rfl

/-- **No common index: the overlap is 0.** -/
theorem ovl_none (w : List Q) (hw : NNW w) (lo hi : Nat) (h : hi ≤ lo) :
    maxQ ratR.zero (A (cum w hi) (N (cum w lo))) = ratR.zero := by
  show cond (bleQ ratR.zero (A (cum w hi) (N (cum w lo)))) (A (cum w hi) (N (cum w lo))) ratR.zero = ratR.zero
  cases BleOf.ble_cases ratR.zero (A (cum w hi) (N (cum w lo))) with
  | inl hb =>
    rw [hb.1]
    show A (cum w hi) (N (cum w lo)) = ratR.zero
    exact eq_of_le2 _ _ (nn_eq _ (A (cum w lo) (N (cum w hi))) (by lib_ring) (mono_le w hw h))
      (nn_eq _ (A (A (cum w hi) (N (cum w lo))) (N ratR.zero)) (by lib_ring) hb.2)
  | inr hb =>
    rw [hb.1]
    rfl

/-- **Exactly the index j in common: the overlap is w_j.** -/
theorem ovl_single (w : List Q) (hw : NNW w) (j : Nat) :
    maxQ ratR.zero (A (cum w (j + 1)) (N (cum w j))) = nthD w j zeroQ := by
  show cond (bleQ ratR.zero (A (cum w (j + 1)) (N (cum w j)))) (A (cum w (j + 1)) (N (cum w j))) ratR.zero = _
  rw [BleOf.ble_of_nn _ _ (nn_eq _ _ (by lib_ring) (cum_step w hw j))]
  show A (A (cum w j) (nthD w j zeroQ)) (N (cum w j)) = _
  lib_ring

end OvlCum

#print axioms OvlCum.NNW
#print axioms OvlCum.nn_eq
#print axioms OvlCum.zero_nn
#print axioms OvlCum.cum_step
#print axioms OvlCum.cum_mono
#print axioms OvlCum.mono_le
#print axioms OvlCum.eq_of_le2
#print axioms OvlCum.max_r
#print axioms OvlCum.max_l
#print axioms OvlCum.min_l
#print axioms OvlCum.min_r
#print axioms OvlCum.ovl_none
#print axioms OvlCum.ovl_single
