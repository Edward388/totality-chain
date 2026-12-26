/-
  T330 piece 3097. found/Pnp3097 -- H67 route (i), MagU piece MU3c-24a: what the round loop computes.
  itR j y applies the round's value map outR (Pnp3081) j times. Starting from the round input with point y, j steps
  of the loop give the round input with point itR j y (loop_val, by shape_step of Pnp3071 and F_at of Pnp3081), so
  the point read off the final state is the code of itR j y (loop_pt) and decodes to itR j y (loop_dec).
    * itR, loop_val, loop_pt, loop_dec.
  CIC dependence: none.
-/
import found.Pnp3096
namespace Found.Pnp3097
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf ptOf_val)
open Found.Pnp3069 (st)
open Found.Pnp3071 (shape_step)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3081 (Fr outR F_at)

variable {T : Ty}

/-- the round value map iterated j times. -/
def itR (f : Ty.D (CT T) -> Ty.D (CT T)) : Nat -> Ty.D (CT T) -> Ty.D (CT T)
  | 0, y => y
  | j + 1, y => itR f j (f y)

/-- **j loop steps from the round input with point y.** -/
theorem loop_val (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool) :
    forall (j : Nat) (y : Ty.D (CT T)),
    iterL (stepR (Fr qf pt)) j (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))) =
      st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) (itR (outR qf pt xs ys cR) j y)))
  | 0, _ => rfl
  | j + 1, y => by
    show iterL (stepR (Fr qf pt)) j (stepR (Fr qf pt)
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y)))) = _
    rw [shape_step, F_at]
    exact loop_val qf pt xs ys cR j (outR qf pt xs ys cR y)

/-- **the point read off the final state.** -/
theorem loop_pt (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (j : Nat) (y : Ty.D (CT T)) :
    ptOf (iterL (stepR (Fr qf pt)) j (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y)))) =
      cV (vc (CT T) (itR (outR qf pt xs ys cR) j y)) := by
  rw [loop_val]
  exact ptOf_val _ _ _ _

theorem loop_dec (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (j : Nat) (y : Ty.D (CT T)) :
    decC (CT T) (ptOf (iterL (stepR (Fr qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))))) = itR (outR qf pt xs ys cR) j y := by
  rw [loop_pt]
  exact decC_ok (CT T) _

end Found.Pnp3097

#print axioms Found.Pnp3097.loop_val
#print axioms Found.Pnp3097.loop_pt
#print axioms Found.Pnp3097.loop_dec
