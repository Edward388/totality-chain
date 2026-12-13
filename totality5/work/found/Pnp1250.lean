/-
  T330 piece 1250. found/Pnp1250 -- (Pnp728 for the short-read machine of Pnp1237) the stack edges of the block graph do not cross (route (a)-2,
  step (vii): the block graph is a path plus k pages, one per stack).

  For register r, an edge w -> j joins the last block w before j that touched a segment s read by
  j (Pnp714: s is segI beta_j or segI beta_j + 1, so s >= segI beta_j). Two such edges w -> j
  (segment s) and w' -> j' (segment s') never cross: w < w' < j < j' is impossible (noncross).
  Proof: j lies between w' and j', so j does not touch s', hence beta_j >= s' b + b and
  s' < segI beta_j <= s (Pnp713.mul_step); w' lies between w and j, so w' does not touch s,
  hence beta_w' >= s b + b > s' b + b, but w' touches s'. So every stack contributes a set of
  pairwise non-crossing edges: the block graph is a k-page graph (a k-pushdown graph), the class
  whose separators Galil, Kannan and Szemeredi (1989) bound from below by n / log^(s) n.
    * touch_ge, touch_lt, noncross.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1249

namespace Found.Pnp1250

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp20 (Cfg)
open Found.Pnp692 (lastB lastB_some lastB_gap)
open Found.Pnp1245 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (mul_step)
open Found.Pnp1249 (beta)

/-- A block that does not touch segment s has its window bottom at least s sz + sz. -/
theorem touch_ge (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r s m : Nat) (h : touchS mw xw p b sz c r s m = false) :
    s * sz + sz <= beta mw xw p b sz c r m := by
  have q : Nat.ble (s * sz + sz) (beta mw xw p b sz c r m) = true := by
    revert h
    show (!(Nat.ble (s * sz + sz) (beta mw xw p b sz c r m))) = false -> _
    cases Nat.ble (s * sz + sz) (beta mw xw p b sz c r m) with
    | true => exact fun _ => rfl
    | false => exact fun e => Bool.noConfusion e
  exact Nat.le_of_ble_eq_true q

/-- A block that touches segment s has its window bottom below s sz + sz. -/
theorem touch_lt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r s m : Nat) (h : touchS mw xw p b sz c r s m = true) :
    beta mw xw p b sz c r m < s * sz + sz := by
  cases Nat.lt_or_ge (beta mw xw p b sz c r m) (s * sz + sz) with
  | inl hl => exact hl
  | inr hg =>
    have q : touchS mw xw p b sz c r s m = false := by
      show (!(Nat.ble (s * sz + sz) (beta mw xw p b sz c r m))) = false
      rw [Nat.ble_eq_true_of_le hg]; rfl
    rw [q] at h; exact Bool.noConfusion h

/-- Stack edges of one register do not cross. -/
theorem noncross (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : 1 <= sz) (c : Cfg) (r s s' w w' j j' : Nat)
    (hw : lastB (touchS mw xw p b sz c r s) j = some w) (hw' : lastB (touchS mw xw p b sz c r s') j' = some w')
    (hs : segI sz (beta mw xw p b sz c r j) <= s) (h1 : w < w') (h2 : w' < j) (h3 : j < j') : False := by
  have a1 := touch_ge mw xw p b sz c r s' j (lastB_gap _ j' w' hw' j h2 h3)
  have sp := segI_spec sz hb (beta mw xw p b sz c r j)
  have a2 : s' < segI sz (beta mw xw p b sz c r j) := by
    cases Nat.lt_or_ge s' (segI sz (beta mw xw p b sz c r j)) with
    | inl hl => exact hl
    | inr hg =>
      cases Nat.lt_or_ge (segI sz (beta mw xw p b sz c r j)) s' with
      | inl hl2 =>
        exact absurd (Nat.lt_of_lt_of_le sp.2 (Nat.le_trans (mul_step sz _ s' hl2) (Nat.le_trans (Nat.le_add_right _ sz) a1)))
          (Nat.lt_irrefl _)
      | inr hg2 =>
        have e : s' = segI sz (beta mw xw p b sz c r j) := Nat.le_antisymm hg2 hg
        rw [e] at a1
        exact absurd (Nat.lt_of_lt_of_le sp.2 a1) (Nat.lt_irrefl _)
  have a3 : s' < s := Nat.lt_of_lt_of_le a2 hs
  have a4 := touch_ge mw xw p b sz c r s w' (lastB_gap _ j w hw w' h1 h2)
  have a5 := touch_lt mw xw p b sz c r s' w' (lastB_some _ j' w' hw').2
  have a6 : s' * sz + sz <= s * sz := mul_step sz s' s a3
  exact absurd (Nat.lt_of_lt_of_le a5 (Nat.le_trans a6 (Nat.le_trans (Nat.le_add_right _ sz) a4))) (Nat.lt_irrefl _)

end Found.Pnp1250

#print axioms Found.Pnp1250.touch_ge
#print axioms Found.Pnp1250.touch_lt
#print axioms Found.Pnp1250.noncross
