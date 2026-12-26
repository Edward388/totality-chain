/-
  T330 piece 3080. found/Pnp3080 -- H67 route (i), MagU piece MU3c-16: the loop invariant in round-input form.
  InvL Bd xs ys cR s says s is the round input with seed list xs, candidate list ys and context enc Y cR, where Y is
  the code of a value y with Bd y. Such a state is a round input (invL_inp) and satisfies InvP of Pnp3075
  (invL_invP). One loop step keeps InvL when the round maps such states to the code of out y and Bd is kept by out
  (invL_step, by shape_step of Pnp3071, since the loop state st X cR Tl Y is that round input).
    * InvL, invL_inp, invL_invP, invL_step.
  CIC dependence: none.
-/
import found.Pnp3079
namespace Found.Pnp3080
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3071 (shape_step)
open Found.Pnp3075 (InvP)
open Found.Pnp3079 (IsInp)

variable {T : Ty}

/-- the loop invariant in round-input form. -/
def InvL (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) : Prop :=
  Exists (fun y : Ty.D (CT T) =>
    s = enc (enc (cList (fun x => x) xs) (enc (cV (vc (CT T) y)) cR)) (enc (cList (fun x => x) ys) []) /\ Bd y)

theorem invL_inp (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    IsInp s :=
  match h with
  | Exists.intro _ hy => Exists.intro xs (Exists.intro ys (Exists.intro _ hy.1))

theorem invL_invP (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    InvP Bd (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) s :=
  match h with
  | Exists.intro y hy => Exists.intro y (And.intro hy.1 hy.2)

/-- **one loop step keeps the invariant in round-input form.** -/
theorem invL_step (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR : List Bool) (F : List Bool -> List Bool)
    (out : Ty.D (CT T) -> Ty.D (CT T))
    (hF : forall y, Bd y -> F (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))) =
      cV (vc (CT T) (out y)))
    (hout : forall y, Bd y -> Bd (out y)) (s : List Bool) (hs : InvL Bd xs ys cR s) :
    InvL Bd xs ys cR (stepR F s) :=
  match hs with
  | Exists.intro y hy => Exists.intro (out y) (And.intro (by
      rw [hy.1]
      have e := shape_step F (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))
      rw [hF y hy.2] at e
      exact e) (hout y hy.2))

end Found.Pnp3080

#print axioms Found.Pnp3080.invL_inp
#print axioms Found.Pnp3080.invL_invP
#print axioms Found.Pnp3080.invL_step
