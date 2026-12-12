/-
  T330 piece 676. found/Pnp676 -- an increasing chain of labels of length l has at most 2^l
  members (route (a)-2, step (v-b): paths of a graph labelled by l bits are short).

  val reads a bit list as a binary number, most significant bit first; it is below 2^l for a list
  of length l (val_lt) and strictly increases along the lexicographic order on lists of one length
  (lt_val). A strictly increasing list of numbers below N has at most N members (incr_len), so a
  chain of labels of length l, each lexicographically below the next, has at most 2^l members
  (chain_len). With Pnp675: removing one edge class halves the longest path.
    * p2, val, IncrN, ChainL; val_lt, lt_val, incr_len, chain_head, chain_incr, len_map, chain_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp675

namespace Found.Pnp676

open Found.Pnp675 (ltL)

def p2 : Nat -> Nat
  | 0 => 1
  | n + 1 => p2 n + p2 n

/-- The binary value, most significant bit first. -/
def val : List Bool -> Nat
  | [] => 0
  | false :: u => val u
  | true :: u => p2 u.length + val u

/-- Strictly increasing numbers. -/
def IncrN : List Nat -> Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x < y /\ IncrN (y :: ys)

/-- Labels of length l, each lexicographically below the next. -/
def ChainL (l : Nat) : List (List Bool) -> Prop
  | [] => True
  | [u] => u.length = l
  | u :: v :: ws => u.length = l /\ ltL u v /\ ChainL l (v :: ws)

theorem val_lt : forall u : List Bool, val u < p2 u.length
  | [] => Nat.zero_lt_one
  | false :: u => Nat.lt_of_lt_of_le (val_lt u) (Nat.le_add_right _ _)
  | true :: u => Nat.add_lt_add_left (val_lt u) _

theorem lt_val : forall (u v : List Bool), u.length = v.length -> ltL u v -> val u < val v
  | [], [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | false :: u, true :: v, hl, _ => by
    have e : u.length = v.length := Nat.succ.inj hl
    show val u < p2 v.length + val v
    rw [<- e]
    exact Nat.lt_of_lt_of_le (val_lt u) (Nat.le_add_right _ _)
  | true :: _, false :: _, _, h => nomatch h
  | false :: u, false :: v, hl, h => lt_val u v (Nat.succ.inj hl) h
  | true :: u, true :: v, hl, h => by
    have e : u.length = v.length := Nat.succ.inj hl
    show p2 u.length + val u < p2 v.length + val v
    rw [e]
    exact Nat.add_lt_add_left (lt_val u v e h) _

theorem incr_len (N : Nat) : forall (x : Nat) (xs : List Nat), IncrN (x :: xs) -> (forall y, y ∈ x :: xs -> y < N) ->
    (x :: xs).length + x <= N
  | x, [], _, hb => by
    show 0 + 1 + x <= N
    rw [Nat.zero_add, Nat.add_comm]
    exact hb x (List.Mem.head _)
  | x, y :: ys, hi, hb => by
    have ih := incr_len N y ys hi.2 (fun z hz => hb z (List.Mem.tail x hz))
    show (y :: ys).length + 1 + x <= N
    have q : (y :: ys).length + 1 + x <= (y :: ys).length + y := by
      rw [Nat.add_assoc]
      have h1 : 1 + x <= y := by rw [Nat.add_comm]; exact hi.1
      exact Nat.add_le_add_left h1 _
    exact Nat.le_trans q ih

theorem chain_head (l : Nat) (v : List Bool) : forall ws : List (List Bool), ChainL l (v :: ws) -> v.length = l
  | [], h => h
  | _ :: _, h => h.1

/-- The values of a chain increase and stay below 2^l. -/
theorem chain_incr (l : Nat) : forall (u : List Bool) (ws : List (List Bool)), ChainL l (u :: ws) ->
    IncrN (val u :: ws.map val) /\ forall y, y ∈ val u :: ws.map val -> y < p2 l
  | u, [], h => And.intro True.intro (fun y hy => by
      cases hy with
      | head => rw [<- h]; exact val_lt u
      | tail _ h' => exact nomatch h')
  | u, v :: ws, h => by
    have ih := chain_incr l v ws h.2.2
    have hv : v.length = l := chain_head l v ws h.2.2
    have hlt : val u < val v := lt_val u v (h.1.trans hv.symm) h.2.1
    refine And.intro (And.intro hlt ih.1) (fun y hy => ?_)
    cases hy with
    | head => rw [<- h.1]; exact val_lt u
    | tail _ h' => exact ih.2 y h'

theorem len_map {β γ : Type} (f : β -> γ) : forall l : List β, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

/-- A chain of labels of length l has at most 2^l members. -/
theorem chain_len (l : Nat) (u : List Bool) (ws : List (List Bool)) (h : ChainL l (u :: ws)) :
    (u :: ws).length <= p2 l := by
  have q := chain_incr l u ws h
  have r := incr_len (p2 l) (val u) (ws.map val) q.1 q.2
  have e : (val u :: ws.map val).length = (u :: ws).length := congrArg Nat.succ (len_map val ws)
  rw [e] at r
  exact Nat.le_trans (Nat.le_add_right _ _) r

end Found.Pnp676

#print axioms Found.Pnp676.val_lt
#print axioms Found.Pnp676.lt_val
#print axioms Found.Pnp676.incr_len
#print axioms Found.Pnp676.chain_head
#print axioms Found.Pnp676.chain_incr
#print axioms Found.Pnp676.len_map
#print axioms Found.Pnp676.chain_len
