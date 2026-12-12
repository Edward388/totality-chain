/-
  T330 piece 728. found/Pnp728 -- the stack edges of the block graph do not cross (route (a)-2,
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
import found.Pnp714

namespace Found.Pnp728

open Found.Pnp20 (Ins Cfg)
open Found.Pnp692 (lastB lastB_some lastB_gap)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (mul_step)
open Found.Pnp714 (beta)

/-- A block that does not touch segment s has its window bottom at least s b + b. -/
theorem touch_ge (p : List Ins) (b : Nat) (c : Cfg) (r s m : Nat) (h : touchS p b c r s m = false) :
    s * b + b <= beta p b c r m := by
  have q : Nat.ble (s * b + b) (beta p b c r m) = true := by
    revert h
    show (!(Nat.ble (s * b + b) (beta p b c r m))) = false -> _
    cases Nat.ble (s * b + b) (beta p b c r m) with
    | true => exact fun _ => rfl
    | false => exact fun e => Bool.noConfusion e
  exact Nat.le_of_ble_eq_true q

/-- A block that touches segment s has its window bottom below s b + b. -/
theorem touch_lt (p : List Ins) (b : Nat) (c : Cfg) (r s m : Nat) (h : touchS p b c r s m = true) :
    beta p b c r m < s * b + b := by
  cases Nat.lt_or_ge (beta p b c r m) (s * b + b) with
  | inl hl => exact hl
  | inr hg =>
    have q : touchS p b c r s m = false := by
      show (!(Nat.ble (s * b + b) (beta p b c r m))) = false
      rw [Nat.ble_eq_true_of_le hg]; rfl
    rw [q] at h; exact Bool.noConfusion h

/-- Stack edges of one register do not cross. -/
theorem noncross (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r s s' w w' j j' : Nat)
    (hw : lastB (touchS p b c r s) j = some w) (hw' : lastB (touchS p b c r s') j' = some w')
    (hs : segI b (beta p b c r j) <= s) (h1 : w < w') (h2 : w' < j) (h3 : j < j') : False := by
  have a1 := touch_ge p b c r s' j (lastB_gap _ j' w' hw' j h2 h3)
  have sp := segI_spec b hb (beta p b c r j)
  have a2 : s' < segI b (beta p b c r j) := by
    cases Nat.lt_or_ge s' (segI b (beta p b c r j)) with
    | inl hl => exact hl
    | inr hg =>
      cases Nat.lt_or_ge (segI b (beta p b c r j)) s' with
      | inl hl2 =>
        exact absurd (Nat.lt_of_lt_of_le sp.2 (Nat.le_trans (mul_step b _ s' hl2) (Nat.le_trans (Nat.le_add_right _ b) a1)))
          (Nat.lt_irrefl _)
      | inr hg2 =>
        have e : s' = segI b (beta p b c r j) := Nat.le_antisymm hg2 hg
        rw [e] at a1
        exact absurd (Nat.lt_of_lt_of_le sp.2 a1) (Nat.lt_irrefl _)
  have a3 : s' < s := Nat.lt_of_lt_of_le a2 hs
  have a4 := touch_ge p b c r s w' (lastB_gap _ j w hw w' h1 h2)
  have a5 := touch_lt p b c r s' w' (lastB_some _ j' w' hw').2
  have a6 : s' * b + b <= s * b := mul_step b s' s a3
  exact absurd (Nat.lt_of_lt_of_le a5 (Nat.le_trans a6 (Nat.le_trans (Nat.le_add_right _ b) a4))) (Nat.lt_irrefl _)

end Found.Pnp728

#print axioms Found.Pnp728.touch_ge
#print axioms Found.Pnp728.touch_lt
#print axioms Found.Pnp728.noncross
