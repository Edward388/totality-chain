/-
  T330 piece 340. found/Pnp340 -- the height of decision trees and of the canonical decision tree
  of a DNF (route W, algorithmic side: third piece toward satisfiability of bounded-depth circuits;
  the quantity bounded by the switching lemma).

  The height of a decision tree is the length of its longest path (ht, with the maximum mx written
  by structural recursion). The query tree of a list of variables adds at most the length of the
  list to the height of its continuations (qry_ht). Hence the canonical tree of a DNF whose terms
  have at most w variables each has height at most w times the number of terms (ct_ht), under every
  partial assignment.
    * mx, ht, Wd;
    * le_mx_l, le_mx_r, mx_le, qry_ht, ct_ht.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp339

namespace Found.Pnp340

open Found.Pnp327 (upd)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT qry vs ct falsT)

/-- The maximum of two naturals, by structural recursion. -/
def mx : Nat -> Nat -> Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => mx a b + 1

theorem le_mx_l : forall a b : Nat, a <= mx a b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl _
  | a + 1, b + 1 => Nat.succ_le_succ (le_mx_l a b)

theorem le_mx_r : forall a b : Nat, b <= mx a b
  | 0, _ => Nat.le_refl _
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (le_mx_r a b)

theorem mx_le : forall a b c : Nat, a <= c -> b <= c -> mx a b <= c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | a + 1, _ + 1, 0, ha, _ => False.elim (Nat.not_succ_le_zero a ha)
  | a + 1, b + 1, c + 1, ha, hb =>
    Nat.succ_le_succ (mx_le a b c (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

/-- The height of a decision tree: the length of its longest path. -/
def ht : DT -> Nat
  | .leaf _ => 0
  | .node _ l r => mx (ht l) (ht r) + 1

/-- The query tree of the list l adds at most |l| to the height of its continuations. -/
theorem qry_ht (k : (Nat -> Option Bool) -> DT) (h : Nat) (hk : forall r, ht (k r) <= h) :
    forall (l : List Nat) (rho : Nat -> Option Bool), ht (qry k l rho) <= h + l.length
  | [], rho => hk rho
  | v :: l, rho => by
    have e : qry k (v :: l) rho = (match rho v with
        | some _ => qry k l rho
        | none => .node v (qry k l (upd rho v false)) (qry k l (upd rho v true))) := rfl
    rw [e]
    cases rho v with
    | some _ => exact Nat.le_trans (qry_ht k h hk l rho) (Nat.le_succ _)
    | none =>
      exact Nat.succ_le_succ (mx_le _ _ _ (qry_ht k h hk l (upd rho v false))
        (qry_ht k h hk l (upd rho v true)))

/-- Every term of D has at most w variables. -/
def Wd (w : Nat) (D : DNF) : Prop := forall t, t ∈ D -> (vs t).length <= w

/-- The canonical tree of a DNF of width w with m terms has height at most w * m. -/
theorem ct_ht (w : Nat) : forall (D : DNF), Wd w D -> forall rho : Nat -> Option Bool,
    ht (ct D rho) <= w * D.length
  | [], _, _ => Nat.zero_le _
  | t :: D, hW, rho => by
    have hD : Wd w D := fun s hs => hW s (List.Mem.tail t hs)
    have ih : forall r, ht (ct D r) <= w * D.length := ct_ht w D hD
    have e : ct (t :: D) rho = (match falsT rho t with
        | true => ct D rho
        | false => qry (fun r => match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
            | true => .leaf true
            | false => ct D r) (vs t) rho) := rfl
    rw [e]
    show _ <= w * D.length + w
    cases falsT rho t with
    | true => exact Nat.le_trans (ih rho) (Nat.le_add_right _ _)
    | false =>
      refine Nat.le_trans (qry_ht _ (w * D.length) (fun r => ?_) (vs t) rho)
        (Nat.add_le_add_left (hW t (List.Mem.head D)) _)
      show ht (match Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
        | true => .leaf true
        | false => ct D r) <= w * D.length
      cases Found.Pnp337.evalTerm (Found.Pnp329.ext r) t with
      | true => exact Nat.zero_le _
      | false => exact ih r

end Found.Pnp340

#print axioms Found.Pnp340.mx
#print axioms Found.Pnp340.ht
#print axioms Found.Pnp340.Wd
#print axioms Found.Pnp340.le_mx_l
#print axioms Found.Pnp340.le_mx_r
#print axioms Found.Pnp340.mx_le
#print axioms Found.Pnp340.qry_ht
#print axioms Found.Pnp340.ct_ht
