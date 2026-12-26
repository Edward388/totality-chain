/-
  T330 piece 3112. found/Pnp3112 -- H67 route (i), MagU piece MU3c-27b: counting over a seed list and choices that
  agree on comparisons.
  The decider of Pnp2685 counts the seed indices m < M whose answer is true (cntB of Pnp2646), the loop counts the
  true entries of the answer list over a seed list (cntL of Pnp3030). With the seed list seedL xm M = [xm 0, ...,
  xm (M-1)] the two counts agree (cntL_seed, from mapB_app and cntL_app). The least-value choice only reads
  comparisons, so two value functions that compare every pair the same way choose the same element (aminA_ble,
  amin_ble).
    * seedL, mapB_app, cntL_seed, aminA_ble, amin_ble.
  CIC dependence: none.
-/
import found.Pnp3111
import found.Pnp2646
namespace Found.Pnp3112
set_option autoImplicit false
open Found.Pnp2636 (amin aminA)
open Found.Pnp2646 (cntB)
open Found.Pnp3030 (cntL cntL_app)
open Found.Pnp3037 (mapB)

/-- the seed list [xm 0, ..., xm (M-1)]. -/
def seedL (xm : Nat -> List Bool) : Nat -> List (List Bool)
  | 0 => []
  | M + 1 => seedL xm M ++ [xm M]

theorem mapB_app (f : List Bool -> Bool) (x : List Bool) : forall l : List (List Bool), mapB f (l ++ [x]) = mapB f l ++ [f x]
  | [] => rfl
  | a :: l => by
    show f a :: mapB f (l ++ [x]) = f a :: (mapB f l ++ [f x])
    rw [mapB_app f x l]

/-- **the count over the seed list is the count over the seed indices.** -/
theorem cntL_seed (f : List Bool -> Bool) (xm : Nat -> List Bool) : forall M : Nat,
    cntL (mapB f (seedL xm M)) = cntB (fun m => f (xm m)) M
  | 0 => rfl
  | M + 1 => by
    show cntL (mapB f (seedL xm M ++ [xm M])) = cntB (fun m => f (xm m)) M + cond (f (xm M)) 1 0
    rw [mapB_app, cntL_app, cntL_seed f xm M]

theorem aminA_ble {X : Type} (A B : X -> Nat) (h : forall x y, Nat.ble (A x) (A y) = Nat.ble (B x) (B y)) :
    forall (l : List X) (b : X), aminA A b l = aminA B b l
  | [], _ => rfl
  | y :: l, b => by
    show aminA A (cond (Nat.ble (A b) (A y)) b y) l = aminA B (cond (Nat.ble (B b) (B y)) b y) l
    rw [h b y]
    exact aminA_ble A B h l _

/-- **choices that agree on all comparisons are equal.** -/
theorem amin_ble {X : Type} (A B : X -> Nat) (h : forall x y, Nat.ble (A x) (A y) = Nat.ble (B x) (B y)) (d : X) :
    forall l : List X, amin A d l = amin B d l
  | [] => rfl
  | y :: l => aminA_ble A B h l y

end Found.Pnp3112

#print axioms Found.Pnp3112.mapB_app
#print axioms Found.Pnp3112.cntL_seed
#print axioms Found.Pnp3112.aminA_ble
#print axioms Found.Pnp3112.amin_ble
