/-
  T330 piece 1240. found/Pnp1240 -- the block map on a window of sz bits, and the segment at the start
  of a block of the short-read machine (route (a)-2, step (viii), PNP_MAP note 91 progress 29:
  Pnp693 for the short-read machine, with segments of sz cells and blocks of b <= sz steps).

  blkS runs b short-read steps on the top sz bits; if m + b <= sz, b steps are blkS with the bottoms
  below sz put back (block_runS). Block i touches segment g of register r when it starts lower than
  g * sz + 2 * sz (touchS). If w is the last block before j that touched segment g, its cells at the
  start of block j are those after block w (seg_lastS); if none did, they are the initial cells
  (seg_initS).

  blkS, touchS; block_runS, away_ofS, seg_lastS, seg_initS.
    * blkS, touchS; block_runS, seg_lastS, seg_initS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1239
import found.Pnp693

namespace Found.Pnp1240

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (top bot tops fr_tops)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)
open Found.Pnp1237 (irunW run_frameW)
open Found.Pnp1239 (AwayS away_cellS cells_stayW seg_fromW)

/-- b short-read steps on the top sz bits alone. -/
def blkS (m : Nat) (xs : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) : Cfg :=
  irunW m xs p b (tops sz c)

/-- b steps are the block map on the top sz bits with the bottoms put back. -/
theorem block_runS (m : Nat) (xs : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : m + b <= sz)
    (c : Cfg) : (irunW m xs p b c).pc = (blkS m xs p b sz c).pc /\
      forall r, (irunW m xs p b c).regs r = (blkS m xs p b sz c).regs r ++ bot sz (c.regs r) := by
  obtain ⟨d, ed⟩ := Found.Pnp1129.le_ex hsz
  have e' : m + d + b = sz := by rw [ed, Nat.add_right_comm]
  have f : Found.Pnp670.Fr (m + d + b) (fun r => bot sz (c.regs r)) c (tops sz c) := by
    rw [e']; exact fr_tops sz c
  have q := run_frameW m xs p (fun r => bot sz (c.regs r)) (m + d) b (Nat.le_add_right m d) c (tops sz c) f
  exact q

/-- Block i (started from c) touches segment g of register r. -/
def touchS (m : Nat) (xs : List (List Bool)) (p : List IIns) (b sz g r : Nat) (c : Cfg) (i : Nat) : Bool :=
  !(Nat.ble (g * sz + sz + sz) ((irunW m xs p (b * i) c).regs r).length)

theorem away_ofS (m : Nat) (xs : List (List Bool)) (p : List IIns) (b sz g r : Nat) (c : Cfg) (i : Nat)
    (h : touchS m xs p b sz g r c i = false) : AwayS sz g r (irunW m xs p (b * i) c) := by
  have q : Nat.ble (g * sz + sz + sz) ((irunW m xs p (b * i) c).regs r).length = true := by
    revert h
    show (!(Nat.ble (g * sz + sz + sz) ((irunW m xs p (b * i) c).regs r).length)) = false -> _
    cases Nat.ble (g * sz + sz + sz) ((irunW m xs p (b * i) c).regs r).length with
    | true => exact fun _ => rfl
    | false => exact fun h => Bool.noConfusion h
  exact Found.Pnp677.ble_le _ _ q

/-- The cells of segment g at the start of block j are those after the last block that touched it. -/
theorem seg_lastS (m : Nat) (xs : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : b <= sz)
    (g r : Nat) (c : Cfg) (j w : Nat) (hw : lastB (touchS m xs p b sz g r c) j = some w) (i : Nat) (hi : i < g * sz + sz) :
    cellB ((irunW m xs p (b * (w + 1)) c).regs r) i = cellB ((irunW m xs p (b * j) c).regs r) i := by
  have hwj := (lastB_some _ j w hw).1
  obtain ⟨n, hn⟩ := Found.Pnp693.le_ex' (w + 1) j hwj
  rw [hn]
  exact seg_fromW m xs p b sz hb c r g w n (fun q hq => away_ofS m xs p b sz g r c (w + 1 + q)
    (lastB_gap _ j w hw (w + 1 + q) (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_add_right _ _))
      (by rw [hn]; exact Nat.add_lt_add_left hq _))) i hi

/-- If no earlier block touched segment g, its cells at the start of block j are the initial ones. -/
theorem seg_initS (m : Nat) (xs : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : b <= sz)
    (g r : Nat) (c : Cfg) (j : Nat) (hn : lastB (touchS m xs p b sz g r c) j = none) (i : Nat) (hi : i < g * sz + sz) :
    cellB (c.regs r) i = cellB ((irunW m xs p (b * j) c).regs r) i :=
  cells_stayW m xs p b c r i j (fun q hq =>
    away_cellS b sz g r i hb _ hi (away_ofS m xs p b sz g r c q (lastB_none _ j hn q hq)))

end Found.Pnp1240

#print axioms Found.Pnp1240.block_runS
#print axioms Found.Pnp1240.away_ofS
#print axioms Found.Pnp1240.seg_lastS
#print axioms Found.Pnp1240.seg_initS
