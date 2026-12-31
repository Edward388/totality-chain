/-
  hodge/OvlIdx.lean — HODGE goal HC-T1d-2c-8c2c-3a (toward the coordinates of a staircase point as overlaps): for a
  list w of nonnegative weights with cumulative sums U (hodge/CumLip.cum), the overlap of the cumulative intervals
  [U a, U b] and [U c, U d] (hodge/OvlLip.ovl) is the overlap of one cumulative interval [U lo, U hi], where lo is the
  larger of a, c and hi the smaller of b, d (given as hypotheses, no Nat.max/Nat.min); so it is 0 when hi <= lo and
  the weight w_lo when hi = lo + 1:
    max_idx, min_idx    maxQ (U a) (U c) = U lo, minQ (U b) (U d) = U hi
    ovl_idx             ovl (U a) (U b) (U c) (U d) = maxQ 0 (U hi - U lo)
    ovl_idx_none        ... = 0 for hi <= lo
    ovl_idx_one         ... = w_lo for hi = lo + 1
  Lean 4 core plus hodge/OvlCum. Proofs by hand.
-/
import hodge.OvlCum

namespace OvlIdx
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip OvlCum

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- **The larger lower end.** -/
theorem max_idx (w : List Q) (hw : NNW w) (a c lo : Nat) (h1 : a ≤ lo) (h2 : c ≤ lo) (h3 : lo = a ∨ lo = c) :
    maxQ (cum w a) (cum w c) = cum w lo := by
  cases h3 with
  | inl e =>
    rw [e] at h2
    rw [e]
    exact OvlCum.max_l w hw a c h2
  | inr e =>
    rw [e] at h1
    rw [e]
    exact OvlCum.max_r w hw a c h1

/-- **The smaller upper end.** -/
theorem min_idx (w : List Q) (hw : NNW w) (b d hi : Nat) (h1 : hi ≤ b) (h2 : hi ≤ d) (h3 : hi = b ∨ hi = d) :
    minQ (cum w b) (cum w d) = cum w hi := by
  cases h3 with
  | inl e =>
    rw [e] at h2
    rw [e]
    exact OvlCum.min_l w hw b d h2
  | inr e =>
    rw [e] at h1
    rw [e]
    exact OvlCum.min_r w hw b d h1

/-- **The overlap of two cumulative intervals is one cumulative overlap.** -/
theorem ovl_idx (w : List Q) (hw : NNW w) (a b c d lo hi : Nat) (l1 : a ≤ lo) (l2 : c ≤ lo) (l3 : lo = a ∨ lo = c)
    (u1 : hi ≤ b) (u2 : hi ≤ d) (u3 : hi = b ∨ hi = d) :
    ovl (cum w a) (cum w b) (cum w c) (cum w d) = maxQ ratR.zero (A (cum w hi) (N (cum w lo))) := by
  show maxQ ratR.zero (A (minQ (cum w b) (cum w d)) (N (maxQ (cum w a) (cum w c)))) = _
  rw [max_idx w hw a c lo l1 l2 l3, min_idx w hw b d hi u1 u2 u3]

/-- **No common index: overlap 0.** -/
theorem ovl_idx_none (w : List Q) (hw : NNW w) (a b c d lo hi : Nat) (l1 : a ≤ lo) (l2 : c ≤ lo)
    (l3 : lo = a ∨ lo = c) (u1 : hi ≤ b) (u2 : hi ≤ d) (u3 : hi = b ∨ hi = d) (h : hi ≤ lo) :
    ovl (cum w a) (cum w b) (cum w c) (cum w d) = ratR.zero := by
  rw [ovl_idx w hw a b c d lo hi l1 l2 l3 u1 u2 u3]
  exact ovl_none w hw lo hi h

/-- **Exactly one common index: overlap w_lo.** -/
theorem ovl_idx_one (w : List Q) (hw : NNW w) (a b c d lo hi : Nat) (l1 : a ≤ lo) (l2 : c ≤ lo)
    (l3 : lo = a ∨ lo = c) (u1 : hi ≤ b) (u2 : hi ≤ d) (u3 : hi = b ∨ hi = d) (h : hi = lo + 1) :
    ovl (cum w a) (cum w b) (cum w c) (cum w d) = nthD w lo zeroQ := by
  rw [ovl_idx w hw a b c d lo hi l1 l2 l3 u1 u2 u3, h]
  exact ovl_single w hw lo

end OvlIdx

#print axioms OvlIdx.max_idx
#print axioms OvlIdx.min_idx
#print axioms OvlIdx.ovl_idx
#print axioms OvlIdx.ovl_idx_none
#print axioms OvlIdx.ovl_idx_one
