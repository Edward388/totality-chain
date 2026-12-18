/-
  T330 piece 1681. found/Pnp1681 -- one node's slot layout in increasing order (route (a)-2, PNP_MAP
  note 91 progress 330, completeness step H6m): a layout whose slots start at increasing offsets, each
  slot ending at or before the next one starts and the last one ending at or before M (GapFrom M w lo,
  starting from lo), has pairwise disjoint cells (gap_pd) that fit below M (gap_fit). So any concrete
  layout of the checker's slot constants (the skeleton cell of register r split into low, high and
  length parts at val (psK r), + s, + s + W, Pnp1419 slot_cell, then the claim, pc, predecessor and
  readout cells) only needs its offsets listed in order.

  GapFrom, gap_lo, gap_alld, gap_pd, gap_le, gap_fit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1679

namespace Found.Pnp1681

set_option autoImplicit false

open Found.Pnp1294 (rA)
open Found.Pnp1653 (len_rA0)
open Found.Pnp1654 (Disj AllD PD ElemC)
open Found.Pnp1679 (Lay nodeC Fit)

/-- Slots in increasing order from lo, the last ending at or before M. -/
def GapFrom (M w : Nat) : Nat -> Lay -> Prop
  | lo, [] => lo <= M
  | lo, d :: Sl => lo <= d.1 /\ GapFrom M w (d.1 + (d.2 w).length) Sl

/-- Every cell of the layout starts at or after lo (shifted by M w). -/
theorem gap_lo (M w : Nat) : forall (lo : Nat) (Sl : Lay), GapFrom M w lo Sl ->
    forall c, ElemC c (nodeC M Sl w) -> lo + M * w <= c.1
  | _, [], _, _, h => nomatch h
  | lo, d :: Sl, hg, c, h => by
    cases h with
    | inl e => rw [<- e]; exact Nat.add_le_add_right hg.1 _
    | inr h' =>
      have r := gap_lo M w _ Sl hg.2 c h'
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hg.1 (Nat.le_add_right _ _)) _) r

theorem gap_alld (M w a : Nat) (l : List Bool) (lo : Nat) (hle : a + l.length <= lo) :
    forall Sl, GapFrom M w lo Sl -> AllD (a + M * w, rA l []) (nodeC M Sl w)
  | [], _ => trivial
  | d :: Sl, hg => by
    refine ⟨Or.inl ?_, gap_alld M w a l lo hle Sl (?_)⟩
    · show a + M * w + (rA l []).length <= d.1 + M * w
      rw [len_rA0]
      have e : a + M * w + l.length = a + l.length + M * w := by
        rw [Nat.add_assoc, Nat.add_comm (M * w), <- Nat.add_assoc]
      rw [e]
      exact Nat.add_le_add_right (Nat.le_trans hle hg.1) _
    · exact weaken M w lo (d.1 + (d.2 w).length) (Nat.le_trans hg.1 (Nat.le_add_right _ _)) Sl hg.2
where
  weaken (M w : Nat) (lo lo' : Nat) (h : lo <= lo') : forall Sl, GapFrom M w lo' Sl -> GapFrom M w lo Sl
    | [], hg => Nat.le_trans h hg
    | _ :: _, hg => ⟨Nat.le_trans h hg.1, hg.2⟩

theorem gap_pd (M w : Nat) : forall (lo : Nat) (Sl : Lay), GapFrom M w lo Sl -> PD (nodeC M Sl w)
  | _, [], _ => trivial
  | _, d :: Sl, hg => ⟨gap_alld M w d.1 (d.2 w) _ (Nat.le_refl _) Sl hg.2, gap_pd M w _ Sl hg.2⟩

theorem gap_le (M w : Nat) : forall (lo : Nat) (Sl : Lay), GapFrom M w lo Sl -> lo <= M
  | _, [], hg => hg
  | _, _ :: Sl, hg => Nat.le_trans hg.1 (Nat.le_trans (Nat.le_add_right _ _) (gap_le M w _ Sl hg.2))

theorem gap_fit (M w : Nat) : forall (lo : Nat) (Sl : Lay), GapFrom M w lo Sl -> Fit M w Sl
  | _, [], _ => trivial
  | _, _ :: Sl, hg => ⟨gap_le M w _ Sl hg.2, gap_fit M w _ Sl hg.2⟩

end Found.Pnp1681

#print axioms Found.Pnp1681.gap_lo
#print axioms Found.Pnp1681.gap_alld
#print axioms Found.Pnp1681.gap_pd
#print axioms Found.Pnp1681.gap_le
#print axioms Found.Pnp1681.gap_fit
