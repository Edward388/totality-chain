/-
  T330 piece 1781. found/Pnp1781 -- cones with node 0 taken out of J (route (a)-2, PNP_MAP note 91
  progress 432, completeness step H7-g3 (v)): with the certificate set jOff J (Pnp1777, node 0 outside
  J) the cone lists Up of Pnp1282 change only by node 0. A cone list of jOff J without node 0 is a
  cone list of J (up_off), and an increasing list has node 0 at most as its first member, so every
  increasing cone list of jOff J has at most one member more than the bound M of the cone lists of J
  (cone_off). This is the bound the Sigma_2 form (ppst_list, Pnp1285) asks for, with M + 1.

  up_off, cone_off.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1282
import found.Pnp1777

namespace Found.Pnp1781

set_option autoImplicit false

open Found.Pnp1282 (Up Inc)
open Found.Pnp1777 (jOff)

theorem jOff_pos (J : Nat -> Bool) (x : Nat) (hx : 0 < x) : jOff J x = J x := by
  cases x with
  | zero => exact absurd hx (Nat.lt_irrefl 0)
  | succ x => rfl

theorem up_off (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) :
    forall l, Up pr (jOff J) j l -> (forall y, y ∈ l -> 0 < y) -> Up pr J j l
  | [], _, _ => Up.nil
  | x :: l, h, hp => by
    cases h with
    | cons _ _ hl hx =>
      have ih := up_off pr J j l hl (fun y hy => hp y (List.Mem.tail _ hy))
      refine Up.cons x l ih ?_
      cases hx with
      | inl e => exact Or.inl e
      | inr q =>
        obtain ⟨h1, v, hv, hJv, hxv⟩ := q
        refine Or.inr ⟨?_, v, hv, ?_, hxv⟩
        · rw [<- jOff_pos J x (hp x (List.Mem.head _))]; exact h1
        · rw [<- jOff_pos J v (hp v (List.Mem.tail _ hv))]; exact hJv

theorem cone_off (pr : Nat -> List Nat) (J : Nat -> Bool) (j M : Nat)
    (hM : forall l, Up pr J j l -> Inc l -> l.length <= M) :
    forall l, Up pr (jOff J) j l -> Inc l -> l.length <= M + 1
  | [], _, _ => Nat.zero_le _
  | x :: l, h, hi => by
    cases hi with
    | cons _ _ hlt hil =>
      cases x with
      | zero =>
        cases h with
        | cons _ _ hl _ =>
          exact Nat.succ_le_succ (hM l (up_off pr J j l hl (fun y hy => hlt y hy)) hil)
      | succ x =>
        have hp : forall y, y ∈ (x + 1) :: l -> 0 < y := by
          intro y hy
          cases hy with
          | head => exact Nat.succ_pos x
          | tail _ hy' => exact Nat.lt_trans (Nat.succ_pos x) (hlt y hy')
        exact Nat.le_trans (hM ((x + 1) :: l) (up_off pr J j _ h hp) (Inc.cons (x + 1) l hlt hil))
          (Nat.le_succ M)

end Found.Pnp1781

#print axioms Found.Pnp1781.jOff_pos
#print axioms Found.Pnp1781.up_off
#print axioms Found.Pnp1781.cone_off
