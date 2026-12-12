/-
  T330 piece 680. found/Pnp680 -- one round of Valiant's depth reduction (route (a)-2, step (v-b)).

  Let the edges E carry labels of length l + 1 that increase lexicographically along every edge.
  Some class m < l + 1 holds at most a 1/(l + 1) share of the edges (Pnp678.small_class). Every edge
  outside class m still increases after deleting position m from both labels, and the new labels
  have length l (reduce_once). Iterating halves the longest path each round while removing few
  edges: the depth reduction PPST needs for its alternating simulation.
    * Inc; inc_fdN, del_len, reduce_once.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp678
import found.Pnp676

namespace Found.Pnp680

open Found.Pnp675 (ltL FD del lt_fd del_lt len_del)
open Found.Pnp677 (fdN fdN_of_FD)
open Found.Pnp678 (cntE small_class)

/-- Every edge goes up in the lexicographic order, all labels of length l. -/
def Inc (l : Nat) (E : List (List Bool × List Bool)) : Prop :=
  forall e, e ∈ E -> e.1.length = l /\ e.2.length = l /\ ltL e.1 e.2

theorem fd_lt : forall (u v : List Bool) (j : Nat), FD u v j -> j < u.length
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, 0, _ => Nat.succ_pos _
  | _ :: u, _ :: v, j + 1, h => Nat.succ_lt_succ (fd_lt u v j h.2)

theorem inc_fdN (l : Nat) (E : List (List Bool × List Bool)) (h : Inc l E) :
    forall e, e ∈ E -> Exists fun j => j < l /\ fdN e.1 e.2 = some j := fun e he =>
  match lt_fd e.1 e.2 (h e he).2.2 with
  | ⟨j, hj⟩ => ⟨j, Nat.lt_of_lt_of_le (fd_lt e.1 e.2 j hj) (Nat.le_of_eq (h e he).1), fdN_of_FD e.1 e.2 j hj⟩

theorem del_len (l m : Nat) (u : List Bool) (hu : u.length = l + 1) (hm : m < l + 1) : (del m u).length = l := by
  have q := len_del m u (Nat.lt_of_lt_of_le hm (Nat.le_of_eq hu.symm))
  rw [hu] at q
  exact Nat.succ.inj q

/-- One round: remove a smallest class m and delete position m from the labels. -/
theorem reduce_once (l : Nat) (E : List (List Bool × List Bool)) (h : Inc (l + 1) E) :
    Exists fun m => m < l + 1 /\ (l + 1) * cntE m E <= E.length /\
      forall e, e ∈ E -> (fdN e.1 e.2 = some m -> False) ->
        (del m e.1).length = l /\ (del m e.2).length = l /\ ltL (del m e.1) (del m e.2) := by
  obtain ⟨m, hm, hc⟩ := small_class l E (inc_fdN (l + 1) E h)
  refine ⟨m, hm, hc, fun e he hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h e he
  obtain ⟨j, hj⟩ := lt_fd e.1 e.2 h3
  refine ⟨del_len l m e.1 h1 hm, del_len l m e.2 h2 hm, del_lt e.1 e.2 m j h3 hj (fun emj => ?_)⟩
  rw [emj] at hne
  exact hne (fdN_of_FD e.1 e.2 j hj)

end Found.Pnp680

#print axioms Found.Pnp680.fd_lt
#print axioms Found.Pnp680.inc_fdN
#print axioms Found.Pnp680.del_len
#print axioms Found.Pnp680.reduce_once
