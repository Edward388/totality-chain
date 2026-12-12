/-
  T330 piece 714. found/Pnp714 -- the predecessor list of a block node (route (a)-2, step (iii): the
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

namespace Found.Pnp714

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI)
open Found.Pnp708 (src)
open Found.Pnp713 (win_seg)
open Found.Pnp687 (mem_app_inv)

def optL : Option Nat -> List Nat
  | none => []
  | some w => [w]

/-- The bottom of the window of block j in register r. -/
def beta (p : List Ins) (b : Nat) (c : Cfg) (r j : Nat) : Nat := (bot b ((St p b c j).regs r)).length

/-- The last touchers of the two window segments of register r. -/
def segP (p : List Ins) (b : Nat) (c : Cfg) (r j : Nat) : List Nat :=
  optL (lastB (touchS p b c r (segI b (beta p b c r j))) j) ++
    optL (lastB (touchS p b c r (segI b (beta p b c r j) + 1)) j)

def predsR (p : List Ins) (b : Nat) (c : Cfg) (j : Nat) : Nat -> List Nat
  | 0 => []
  | r + 1 => predsR p b c j r ++ segP p b c r j

def prevL : Nat -> List Nat
  | 0 => []
  | j + 1 => [j]

def preds (p : List Ins) (b : Nat) (c : Cfg) (k j : Nat) : List Nat := prevL j ++ predsR p b c j k

theorem mem_l {x : Nat} : forall (l1 l2 : List Nat), x ∈ l1 -> x ∈ l1 ++ l2
  | [], _, h => nomatch h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_l l1 l2 h')

theorem mem_r {x : Nat} : forall (l1 l2 : List Nat), x ∈ l2 -> x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: l1, l2, h => List.Mem.tail _ (mem_r l1 l2 h)

theorem mem_one {i w : Nat} (h : i ∈ [w]) : i = w := by
  cases h with
  | head => rfl
  | tail _ h' => exact nomatch h'

theorem optL_lt (q : Nat -> Bool) (j i : Nat) (h : i ∈ optL (lastB q j)) : i < j := by
  revert h
  cases e : lastB q j with
  | none => intro h; exact nomatch h
  | some w =>
    intro h
    rw [mem_one h]
    exact (lastB_some q j w e).1

theorem predsR_lt (p : List Ins) (b : Nat) (c : Cfg) (j i : Nat) : forall k, i ∈ predsR p b c j k -> i < j
  | 0, h => nomatch h
  | k + 1, h => by
    cases mem_app_inv _ _ h with
    | inl h1 => exact predsR_lt p b c j i k h1
    | inr h2 =>
      cases mem_app_inv _ _ h2 with
      | inl h3 => exact optL_lt _ j i h3
      | inr h4 => exact optL_lt _ j i h4

theorem preds_lt (p : List Ins) (b : Nat) (c : Cfg) (k j i : Nat) (h : i ∈ preds p b c k j) : i < j := by
  cases mem_app_inv _ _ h with
  | inl h1 =>
    revert h1
    cases j with
    | zero => intro h1; exact nomatch h1
    | succ j =>
      intro h1
      rw [mem_one h1]
      exact Nat.lt_succ_self j
  | inr h2 => exact predsR_lt p b c j i k h2

theorem len_app (A B : List Nat) : (A ++ B).length = A.length + B.length := Found.Pnp668.len_app A B

theorem len_optL : forall o : Option Nat, (optL o).length <= 1
  | none => Nat.zero_le 1
  | some _ => Nat.le_refl 1

theorem predsR_len (p : List Ins) (b : Nat) (c : Cfg) (j : Nat) : forall k, (predsR p b c j k).length <= k + k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show (predsR p b c j k ++ segP p b c k j).length <= k + 1 + (k + 1)
    rw [len_app]
    have e : k + 1 + (k + 1) = (k + k) + (1 + 1) := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm 1 k 1]
    rw [e]
    refine Nat.add_le_add (predsR_len p b c j k) ?_
    show (optL _ ++ optL _).length <= 1 + 1
    rw [len_app]
    exact Nat.add_le_add (len_optL _) (len_optL _)

theorem preds_len (p : List Ins) (b : Nat) (c : Cfg) (k j : Nat) : (preds p b c k j).length <= 1 + (k + k) := by
  show (prevL j ++ predsR p b c j k).length <= 1 + (k + k)
  rw [len_app]
  refine Nat.add_le_add ?_ (predsR_len p b c j k)
  cases j with
  | zero => exact Nat.zero_le 1
  | succ j => exact Nat.le_refl 1

theorem segP_in (p : List Ins) (b : Nat) (c : Cfg) (j : Nat) : forall k r, r < k -> forall i, i ∈ segP p b c r j ->
    i ∈ predsR p b c j k
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, r, h, i, hi => by
    cases Nat.lt_or_ge r k with
    | inl hl => exact mem_l _ _ (segP_in p b c j k r hl i hi)
    | inr hg =>
      have e : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e] at hi
      exact mem_r _ _ hi

/-- The source of every window cell of a register r < k is a predecessor. -/
theorem preds_cover (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k r j i w : Nat) (hr : r < k)
    (h1 : beta p b c r j <= i) (h2 : i < beta p b c r j + b) (hw : src p b c r i j = some w) :
    w ∈ preds p b c k j := by
  refine mem_r _ _ (segP_in p b c j k r hr w ?_)
  have hw' : lastB (touchS p b c r (segI b i)) j = some w := hw
  cases win_seg b hb (beta p b c r j) i h1 h2 with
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

end Found.Pnp714

#print axioms Found.Pnp714.mem_l
#print axioms Found.Pnp714.mem_r
#print axioms Found.Pnp714.mem_one
#print axioms Found.Pnp714.optL_lt
#print axioms Found.Pnp714.predsR_lt
#print axioms Found.Pnp714.preds_lt
#print axioms Found.Pnp714.len_app
#print axioms Found.Pnp714.len_optL
#print axioms Found.Pnp714.predsR_len
#print axioms Found.Pnp714.preds_len
#print axioms Found.Pnp714.segP_in
#print axioms Found.Pnp714.preds_cover
