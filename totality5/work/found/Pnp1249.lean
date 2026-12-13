/-
  T330 piece 1249. found/Pnp1249 -- (Pnp714 for the short-read machine of Pnp1237) the predecessor list of a block node (route (a)-2, step (iii): the
  PPST block graph with in-degree at most 1 + 2k).

  preds k j lists block j - 1 and, for each register r < k, the last earlier blocks that touched the
  segments segI beta and segI beta + 1 of the window bottom beta = |bot b (regs r)| of block j. Every
  predecessor is an earlier block (preds_lt), there are at most 1 + 2k of them (preds_len), and the
  source block of every window cell of every register r < k is among them (preds_cover, from
  Pnp713.win_seg). With Pnp711.node_step the output of block j is computed from the outputs of these
  predecessors.
    * optL, beta, segP, predsR, prevL, preds; mem_l, mem_r, mem_one, optL_lt, predsR_lt, preds_lt, len_app, len_optL, predsR_len, preds_len,
      segP_in, preds_cover.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp713
import found.Pnp687
import found.Pnp714
import found.Pnp1248

namespace Found.Pnp1249

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp714 (optL prevL mem_l mem_r mem_one optL_lt len_app len_optL)

open Found.Pnp20 (Cfg)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp707 (segI)
open Found.Pnp1248 (src)
open Found.Pnp713 (win_seg)
open Found.Pnp687 (mem_app_inv)

/-- The bottom of the window of block j in register r. -/
def beta (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r j : Nat) : Nat := (bot sz ((St mw xw p b c j).regs r)).length

/-- The last touchers of the two window segments of register r. -/
def segP (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r j : Nat) : List Nat :=
  optL (lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r j))) j) ++
    optL (lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r j) + 1)) j)

def predsR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (j : Nat) : Nat -> List Nat
  | 0 => []
  | r + 1 => predsR mw xw p b sz c j r ++ segP mw xw p b sz c r j

def preds (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k j : Nat) : List Nat := prevL j ++ predsR mw xw p b sz c j k

theorem predsR_lt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (j i : Nat) : forall k, i ∈ predsR mw xw p b sz c j k -> i < j
  | 0, h => nomatch h
  | k + 1, h => by
    cases mem_app_inv _ _ h with
    | inl h1 => exact predsR_lt mw xw p b sz c j i k h1
    | inr h2 =>
      cases mem_app_inv _ _ h2 with
      | inl h3 => exact optL_lt _ j i h3
      | inr h4 => exact optL_lt _ j i h4

theorem preds_lt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k j i : Nat) (h : i ∈ preds mw xw p b sz c k j) : i < j := by
  cases mem_app_inv _ _ h with
  | inl h1 =>
    revert h1
    cases j with
    | zero => intro h1; exact nomatch h1
    | succ j =>
      intro h1
      rw [mem_one h1]
      exact Nat.lt_succ_self j
  | inr h2 => exact predsR_lt mw xw p b sz c j i k h2

theorem predsR_len (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (j : Nat) : forall k, (predsR mw xw p b sz c j k).length <= k + k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show (predsR mw xw p b sz c j k ++ segP mw xw p b sz c k j).length <= k + 1 + (k + 1)
    rw [len_app]
    have e : k + 1 + (k + 1) = (k + k) + (1 + 1) := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm 1 k 1]
    rw [e]
    refine Nat.add_le_add (predsR_len mw xw p b sz c j k) ?_
    show (optL _ ++ optL _).length <= 1 + 1
    rw [len_app]
    exact Nat.add_le_add (len_optL _) (len_optL _)

theorem preds_len (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k j : Nat) : (preds mw xw p b sz c k j).length <= 1 + (k + k) := by
  show (prevL j ++ predsR mw xw p b sz c j k).length <= 1 + (k + k)
  rw [len_app]
  refine Nat.add_le_add ?_ (predsR_len mw xw p b sz c j k)
  cases j with
  | zero => exact Nat.zero_le 1
  | succ j => exact Nat.le_refl 1

theorem segP_in (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (j : Nat) : forall k r, r < k -> forall i, i ∈ segP mw xw p b sz c r j ->
    i ∈ predsR mw xw p b sz c j k
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, r, h, i, hi => by
    cases Nat.lt_or_ge r k with
    | inl hl => exact mem_l _ _ (segP_in mw xw p b sz c j k r hl i hi)
    | inr hg =>
      have e : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e] at hi
      exact mem_r _ _ hi

/-- The source of every window cell of a register r < k is a predecessor. -/
theorem preds_cover (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : 1 <= sz) (c : Cfg) (k r j i w : Nat) (hr : r < k)
    (h1 : beta mw xw p b sz c r j <= i) (h2 : i < beta mw xw p b sz c r j + sz) (hw : src mw xw p b sz c r i j = some w) :
    w ∈ preds mw xw p b sz c k j := by
  refine mem_r _ _ (segP_in mw xw p b sz c j k r hr w ?_)
  have hw' : lastB (touchS mw xw p b sz c r (segI sz i)) j = some w := hw
  cases win_seg sz hb (beta mw xw p b sz c r j) i h1 h2 with
  | inl e =>
    rw [e] at hw'
    refine mem_l _ _ ?_
    rw [hw']
    exact List.Mem.head _
  | inr e =>
    rw [e] at hw'
    refine mem_r _ _ ?_
    rw [hw']
    exact List.Mem.head _

end Found.Pnp1249

#print axioms Found.Pnp1249.predsR_lt
#print axioms Found.Pnp1249.preds_lt
#print axioms Found.Pnp1249.predsR_len
#print axioms Found.Pnp1249.preds_len
#print axioms Found.Pnp1249.segP_in
#print axioms Found.Pnp1249.preds_cover
