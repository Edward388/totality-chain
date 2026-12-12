/-
  T330 piece 684. found/Pnp684 -- after the rounds, every path of kept edges is short (route (a)-2,
  step (v-b): the conclusion of Valiant's depth reduction).

  PathK E keep us says consecutive nodes of us are joined by kept edges of E. If every kept edge
  increases from f of its tail to f of its head with labels of length l (Pnp683.iter_rounds), the
  images of the nodes of such a path form a lexicographic chain (path_chain), so a path has at most
  2^l nodes (path_len, by Pnp676.chain_len). Together: from labels of length l + r, dropping the
  edges counted by r rounds leaves only paths with at most 2^l nodes (short_paths).
    * PathK; path_chain, len_mapL, path_len, short_paths.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp683

namespace Found.Pnp684

open Found.Pnp675 (ltL)
open Found.Pnp676 (p2 ChainL chain_len)
open Found.Pnp680 (Inc)
open Found.Pnp683 (Bnd sumL drops iter_rounds)

/-- Consecutive nodes are joined by kept edges of E. -/
def PathK (E : List (List Bool × List Bool)) (keep : List Bool × List Bool -> Bool) : List (List Bool) -> Prop
  | [] => True
  | [_] => True
  | u :: v :: us => (u, v) ∈ E /\ keep (u, v) = true /\ PathK E keep (v :: us)

theorem path_chain (E : List (List Bool × List Bool)) (keep : List Bool × List Bool -> Bool) (f : List Bool -> List Bool)
    (l : Nat) (hk : forall e, e ∈ E -> keep e = true -> (f e.1).length = l /\ (f e.2).length = l /\ ltL (f e.1) (f e.2)) :
    forall (u v : List Bool) (us : List (List Bool)), PathK E keep (u :: v :: us) -> ChainL l ((u :: v :: us).map f)
  | u, v, [], h => by
    have q := hk (u, v) h.1 h.2.1
    exact ⟨q.1, q.2.2, q.2.1⟩
  | u, v, w :: us, h => by
    have q := hk (u, v) h.1 h.2.1
    exact ⟨q.1, q.2.2, path_chain E keep f l hk v w us h.2.2⟩

theorem len_mapL (f : List Bool -> List Bool) : forall us : List (List Bool), (us.map f).length = us.length
  | [] => rfl
  | _ :: us => congrArg Nat.succ (len_mapL f us)

theorem one_le_p2 : forall l : Nat, 1 <= p2 l
  | 0 => Nat.le_refl 1
  | l + 1 => Nat.le_trans (one_le_p2 l) (Nat.le_add_right _ _)

/-- A path of kept edges has at most 2^l nodes. -/
theorem path_len (E : List (List Bool × List Bool)) (keep : List Bool × List Bool -> Bool) (f : List Bool -> List Bool)
    (l : Nat) (hk : forall e, e ∈ E -> keep e = true -> (f e.1).length = l /\ (f e.2).length = l /\ ltL (f e.1) (f e.2)) :
    forall us : List (List Bool), PathK E keep us -> us.length <= p2 l
  | [], _ => Nat.zero_le _
  | [_], _ => one_le_p2 l
  | u :: v :: us, h => by
    have q := chain_len l (f u) ((v :: us).map f) (path_chain E keep f l hk u v us h)
    have e : (f u :: (v :: us).map f).length = (u :: v :: us).length := len_mapL f (u :: v :: us)
    rw [e] at q
    exact q

/-- Depth reduction: from labels of length l + r, drop sumL cs edges and every remaining path has at
    most 2^l nodes. -/
theorem short_paths (l r : Nat) (E : List (List Bool × List Bool)) (h : Inc (l + r) E) :
    Exists fun keep : List Bool × List Bool -> Bool => Exists fun cs : List Nat =>
      cs.length = r /\ Bnd E.length l cs /\ drops keep E = sumL cs /\
      forall us, PathK E keep us -> us.length <= p2 l :=
  match iter_rounds l r E h with
  | ⟨keep, f, cs, h1, h2, h3, h4⟩ => ⟨keep, cs, h1, h2, h3, path_len E keep f l h4⟩

end Found.Pnp684

#print axioms Found.Pnp684.path_chain
#print axioms Found.Pnp684.len_mapL
#print axioms Found.Pnp684.one_le_p2
#print axioms Found.Pnp684.path_len
#print axioms Found.Pnp684.short_paths
