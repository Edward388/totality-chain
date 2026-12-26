/-
  T330 piece 3099. found/Pnp3099 -- H67 route (i), MagU piece MU3c-24c: the loop and the rounds of OPS Theorem 4.
  If a view g of the loop value turns one least-count choice into appending one chosen point to the point list
  (g (f y) = g y ++ [step (g y)]), then j iterations of the choice turn into j rounds iterP step j of Pnp2638
  (it_iterP). With f the round value map of the loop (Pnp3098) this gives the point list after the loop
  (loop_iterP): the loop computes exactly the rounds of the decider, once one round is matched.
    * it_iterP, loop_iterP.
  CIC dependence: none.
-/
import found.Pnp3098
import found.Pnp2638
namespace Found.Pnp3099
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3081 (Fr outR)
open Found.Pnp3097 (itR loop_dec)

variable {T : Ty}

/-- **iterating a step that appends one point.** -/
theorem it_iterP {A X : Type} (f : A -> A) (g : A -> List X) (step : List X -> X)
    (h : forall y, g (f y) = g y ++ [step (g y)]) : forall (j : Nat) (y : A),
    g (Nat.rec (motive := fun _ => A -> A) (fun y => y) (fun _ r y => r (f y)) j y) = iterP step j (g y)
  | 0, _ => rfl
  | j + 1, y => by
    show g (Nat.rec (motive := fun _ => A -> A) (fun y => y) (fun _ r y => r (f y)) j (f y)) = iterP step j (g y ++ [step (g y)])
    rw [it_iterP f g step h j (f y), h y]

theorem itR_rec (f : Ty.D (CT T) -> Ty.D (CT T)) : forall (j : Nat) (y : Ty.D (CT T)),
    itR f j y = Nat.rec (motive := fun _ => Ty.D (CT T) -> Ty.D (CT T)) (fun y => y) (fun _ r y => r (f y)) j y
  | 0, _ => rfl
  | j + 1, y => itR_rec f j (f y)

/-- **the loop computes the rounds once one round is matched.** -/
theorem loop_iterP {X : Type} (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool))
    (cR : List Bool) (g : Ty.D (CT T) -> List X) (step : List X -> X)
    (h : forall y, g (outR qf pt xs ys cR y) = g y ++ [step (g y)]) (j : Nat) (y : Ty.D (CT T)) :
    g (decC (CT T) (ptOf (iterL (stepR (Fr qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y)))))) = iterP step j (g y) := by
  rw [loop_dec, itR_rec]
  exact it_iterP (outR qf pt xs ys cR) g step h j y

end Found.Pnp3099

#print axioms Found.Pnp3099.it_iterP
#print axioms Found.Pnp3099.itR_rec
#print axioms Found.Pnp3099.loop_iterP
