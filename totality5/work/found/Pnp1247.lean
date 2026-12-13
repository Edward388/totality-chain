/-
  T330 piece 1247. found/Pnp1247 -- (Pnp705 for the short-read machine of Pnp1237) a window of b cells lies in two consecutive segments (route (a)-2,
  step (iii): in-degree at most two per stack for reading).

  For b >= 1 every position beta lies in some segment s: s * b <= beta < s * b + b (seg_of, by
  induction on beta, no division). If beta < s * b + b, every i < beta + b lies below
  s * b + b or in segment s + 1 (two_segs). With Pnp702.seg_after: the window of block j, the cells from beta_j up to
  its start height (at most b of them), is read from the outputs of the last touchers of two
  segments per stack (window_two).
    * seg_of, two_segs, window_two.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1246
import found.Pnp705

namespace Found.Pnp1247

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp705 (seg_of two_segs)

open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1245 (seg_after)

/-- Each window cell of block j is a cell after the last toucher of segment s or of segment s + 1. -/
theorem window_two (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (r s j beta i : Nat) (h1 : beta < s * sz + sz)
    (h3 : i < beta + sz) (w0 w1 : Nat) (hw0 : lastB (touchS mw xw p b sz c r s) j = some w0)
    (hw1 : lastB (touchS mw xw p b sz c r (s + 1)) j = some w1) :
    cellB ((St mw xw p b c j).regs r) i = cellB ((St mw xw p b c (w0 + 1)).regs r) i \/
      cellB ((St mw xw p b c j).regs r) i = cellB ((St mw xw p b c (w1 + 1)).regs r) i := by
  cases two_segs sz s beta i h1 h3 with
  | inl q => exact Or.inl (seg_after mw xw p b sz hsz c r s j w0 hw0 i q).symm
  | inr q => exact Or.inr (seg_after mw xw p b sz hsz c r (s + 1) j w1 hw1 i q.2).symm

end Found.Pnp1247

#print axioms Found.Pnp1247.window_two
