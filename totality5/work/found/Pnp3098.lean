/-
  T330 piece 3098. found/Pnp3098 -- H67 route (i), MagU piece MU3c-24b: the round value map in plain terms.
  The round's value map outR of Pnp3081 picks, among the counted candidates (count of yes answers, point), the one
  with the least count, starting from the current point y (outR_val, by den_roundT of Pnp3033). So the loop computes
  j iterations of this plain least-count choice (loop_amin, with loop_dec of Pnp3097).
    * outR_val, itA, itR_eq, loop_amin.
  CIC dependence: none.
-/
import found.Pnp3097
namespace Found.Pnp3098
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (mapC)
open Found.Pnp3033 (den_roundT)
open Found.Pnp3065 (usOf)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3081 (Fr outR)
open Found.Pnp3097 (itR loop_dec)

variable {T : Ty}

/-- **the round value map is the least-count choice.** -/
theorem outR_val (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) :
    outR qf pt xs ys cR y = Found.Pnp2636.amin (fun p : Nat × Ty.D T => p.1) y
      (mapC (usOf qf pt (enc (cV (vc (CT T) y)) cR) xs ys)) :=
  den_roundT _ _ _

/-- the least-count choice iterated j times. -/
def itA (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool) :
    Nat -> Ty.D (CT T) -> Ty.D (CT T)
  | 0, y => y
  | j + 1, y => itA qf pt xs ys cR j
      (Found.Pnp2636.amin (fun p : Nat × Ty.D T => p.1) y (mapC (usOf qf pt (enc (cV (vc (CT T) y)) cR) xs ys)))

theorem itR_eq (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool) :
    forall (j : Nat) (y : Ty.D (CT T)), itR (outR qf pt xs ys cR) j y = itA qf pt xs ys cR j y
  | 0, _ => rfl
  | j + 1, y => by
    show itR (outR qf pt xs ys cR) j (outR qf pt xs ys cR y) = itA qf pt xs ys cR j _
    rw [outR_val]
    exact itR_eq qf pt xs ys cR j _

/-- **the loop computes j least-count choices.** -/
theorem loop_amin (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (j : Nat) (y : Ty.D (CT T)) :
    decC (CT T) (ptOf (iterL (stepR (Fr qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))))) = itA qf pt xs ys cR j y := by
  rw [loop_dec]
  exact itR_eq qf pt xs ys cR j y

end Found.Pnp3098

#print axioms Found.Pnp3098.outR_val
#print axioms Found.Pnp3098.itR_eq
#print axioms Found.Pnp3098.loop_amin
