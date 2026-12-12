/-
  T330 piece 729. found/Pnp729 -- the stack edges of one register are laminar (route (a)-2,
  step (vii): one page of the block graph is a nested family of intervals).

  Read an edge w -> j of register r as the interval [w, j]. For two edges of the same register with
  w < w' (each read at a segment at least the segment of its reader's window bottom), either the
  second starts at or after the end of the first (j <= w') or lies inside it (j' <= j) (laminar,
  from Pnp728.noncross). So the intervals of one page form a forest under inclusion, the structure
  on which a segregator for one page is built (each interval's inside is cut off by its two ends).
    * laminar.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp728

namespace Found.Pnp729

open Found.Pnp20 (Ins Cfg)
open Found.Pnp692 (lastB)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI)
open Found.Pnp714 (beta)
open Found.Pnp728 (noncross)

/-- Two edges of one register are disjoint or nested. -/
theorem laminar (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r s s' w w' j j' : Nat)
    (hw : lastB (touchS p b c r s) j = some w) (hw' : lastB (touchS p b c r s') j' = some w')
    (hs : segI b (beta p b c r j) <= s) (h1 : w < w') : j <= w' \/ j' <= j := by
  cases Nat.lt_or_ge w' j with
  | inr hg => exact Or.inl hg
  | inl hl =>
    cases Nat.lt_or_ge j j' with
    | inl hl2 => exact absurd (noncross p b hb c r s s' w w' j j' hw hw' hs h1 hl hl2) (fun f => f)
    | inr hg2 => exact Or.inr hg2

end Found.Pnp729

#print axioms Found.Pnp729.laminar
