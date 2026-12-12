/-
  T330 piece 650. found/Pnp650 -- the stack of the tree loop stays short (route W, algorithmic
  side: a bound on the stack of Pnp635.iterG for trees with at most K children per node).

  SB M K S says that every nonempty suffix p :: T of the stack S has length plus p.1 K at most
  (M + 1) K. Replacing the top entry of fuel m + 1 by at most K entries of fuel m keeps SB
  (sb_push), so does a pop, and so every step of the loop keeps SB (sb_step, sb_iter) when every
  node has at most K children. SB bounds the length of the stack by (M + 1) K (sb_len), and the
  one-entry stack [(M, x)] satisfies SB for K >= 1 (sb_one).
    * SB;
    * len_mapF, e_la, e_p2, e_p3, e_p1, e_p4, len_app, sb_tail, sb_push, sb_step, sb_iter, sb_len, sb_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp649
import lib.Semi

namespace Found.Pnp650

open Found.Pnp635 (mapF stepG iterG)
open Found.Pnp648 (sg_leaf sg_inner)
open Found.Pnp649 (iter_shift)

/-- Every nonempty suffix p :: T has length plus p.1 K at most (M + 1) K. -/
def SB {α : Type} (M K : Nat) : List (Nat × α) -> Prop
  | [] => True
  | p :: T => T.length + 1 + p.1 * K <= (M + 1) * K /\ SB M K T

theorem len_mapF {α : Type} (m : Nat) : forall ys : List α, (mapF m ys).length = ys.length
  | [] => rfl
  | _ :: ys => congrArg Nat.succ (len_mapF m ys)

theorem e_la (a b : Nat) : a + b + 1 = a + 1 + b := by lib_nat
theorem e_p2 (y t mK : Nat) : y + t + 1 + mK = (y + 1) + (t + mK) := by lib_nat
theorem e_p3 (t mK K : Nat) : t + 1 + (mK + K) = K + (t + mK) + 1 := by lib_nat
theorem e_p1 (M K : Nat) : 0 + 1 + M * K = M * K + 1 := by lib_nat
theorem e_p4 (M K : Nat) : (M + 1) * K = M * K + K := by lib_nat

theorem len_app {β : Type} : forall (A B : List β), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B]
    exact e_la A.length B.length

/-- Pushing at most K entries of fuel m in place of an entry of fuel m + 1 keeps SB. -/
theorem sb_push {α : Type} (M K m : Nat) (T : List (Nat × α)) (hT : SB M K T)
    (h : T.length + 1 + (m + 1) * K <= (M + 1) * K) :
    forall ys : List α, ys.length <= K -> SB M K (mapF m ys ++ T)
  | [], _ => hT
  | y :: ys, hy => by
    refine ⟨?_, sb_push M K m T hT h ys (Nat.le_trans (Nat.le_succ _) hy)⟩
    show (mapF m ys ++ T).length + 1 + m * K <= (M + 1) * K
    rw [len_app, len_mapF]
    rw [e_p4 m K] at h
    have h2 : ys.length + 1 <= K := hy
    rw [e_p2]
    rw [e_p3] at h
    exact Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_trans (Nat.le_succ _) h)

theorem sb_tail {α : Type} (M K : Nat) (p : Nat × α) (T : List (Nat × α)) (h : SB M K (p :: T)) : SB M K T := h.2

/-- One step keeps SB when every node has at most K children. -/
theorem sb_step {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (M K : Nat)
    (hK : forall x, (kids x).length <= K) (a : Nat) :
    forall S : List (Nat × α), SB M K S -> SB M K (stepG lf v kids a S).2
  | [], h => h
  | (0, x) :: S, h => h.2
  | (m + 1, x) :: S, h => by
    cases e : lf x with
    | true =>
      rw [sg_leaf lf v kids a m x S e]
      exact h.2
    | false =>
      rw [sg_inner lf v kids a m x S e]
      exact sb_push M K m S h.2 h.1 (kids x) (hK x)

theorem sb_iter {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (M K : Nat)
    (hK : forall x, (kids x).length <= K) : forall (j : Nat) (p : Nat × List (Nat × α)), SB M K p.2 ->
      SB M K (iterG lf v kids j p).2
  | 0, _, h => h
  | j + 1, p, h => sb_step lf v kids M K hK _ _ (sb_iter lf v kids M K hK j p h)

/-- SB bounds the length of the stack. -/
theorem sb_len {α : Type} (M K : Nat) : forall S : List (Nat × α), SB M K S -> S.length <= (M + 1) * K
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.le_trans (Nat.le_add_right _ _) h.1

theorem sb_one {α : Type} (M K : Nat) (hK : 1 <= K) (x : α) : SB M K [(M, x)] := by
  refine ⟨?_, True.intro⟩
  show 0 + 1 + M * K <= (M + 1) * K
  rw [e_p1, e_p4]
  exact Nat.add_le_add_left hK _

end Found.Pnp650

#print axioms Found.Pnp650.len_mapF
#print axioms Found.Pnp650.e_la
#print axioms Found.Pnp650.e_p2
#print axioms Found.Pnp650.e_p3
#print axioms Found.Pnp650.e_p1
#print axioms Found.Pnp650.e_p4
#print axioms Found.Pnp650.len_app
#print axioms Found.Pnp650.sb_push
#print axioms Found.Pnp650.sb_tail
#print axioms Found.Pnp650.sb_step
#print axioms Found.Pnp650.sb_iter
#print axioms Found.Pnp650.sb_len
#print axioms Found.Pnp650.sb_one
