/-
  T330 piece 357. found/Pnp357 -- pointwise equal assignments behave alike (route W, algorithmic
  side: twentieth piece toward satisfiability of bounded-depth circuits; the multi-block decoder
  rebuilds assignments only up to pointwise equality, without function extensionality).

  If r and r' agree at every variable, then so do their extensions by a path (updL_congr), they
  falsify the same terms (falsT_congr), the first term not falsified is the same (firstNF_congr),
  and freeing a list keeps them equal (clr_congr).
    * litF_congr, falsT_congr, updL_congr, firstNF_congr, clr_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp356

namespace Found.Pnp357

open Found.Pnp335 (upd_congr)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (litF falsT)
open Found.Pnp344 (updL)
open Found.Pnp349 (firstNF)
open Found.Pnp352 (clr memB)

theorem litF_congr (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) (l : Bool × Nat) :
    litF r l = litF r' l := by
  show (match r l.2 with
    | none => false
    | some b => Found.Pnp339.opp b l.1) =
    (match r' l.2 with
    | none => false
    | some b => Found.Pnp339.opp b l.1)
  rw [h l.2]

theorem falsT_congr (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) :
    forall t : Term, falsT r t = falsT r' t
  | [] => rfl
  | l :: t => by
    show (litF r l || falsT r t) = (litF r' l || falsT r' t)
    rw [litF_congr r r' h l, falsT_congr r r' h t]

theorem updL_congr : forall (p : List (Nat × Bool)) (r r' : Nat -> Option Bool),
    (forall w, r w = r' w) -> forall w, updL r p w = updL r' p w
  | [], _, _, h => h
  | (v, b) :: p, r, r', h =>
    updL_congr p (Found.Pnp327.upd r v b) (Found.Pnp327.upd r' v b) (upd_congr r r' h v b)

theorem firstNF_congr (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) :
    forall D : DNF, firstNF r D = firstNF r' D
  | [] => rfl
  | t :: D => by
    show (match falsT r t with
      | true => (firstNF r D).map Nat.succ
      | false => some 0) =
      (match falsT r' t with
      | true => (firstNF r' D).map Nat.succ
      | false => some 0)
    rw [falsT_congr r r' h t, firstNF_congr r r' h D]

theorem clr_congr (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) (B : List Nat) :
    forall w, clr r B w = clr r' B w := fun w => by
  show (match memB w B with
    | true => none
    | false => r w) =
    (match memB w B with
    | true => none
    | false => r' w)
  rw [h w]

end Found.Pnp357

#print axioms Found.Pnp357.litF_congr
#print axioms Found.Pnp357.falsT_congr
#print axioms Found.Pnp357.updL_congr
#print axioms Found.Pnp357.firstNF_congr
#print axioms Found.Pnp357.clr_congr
