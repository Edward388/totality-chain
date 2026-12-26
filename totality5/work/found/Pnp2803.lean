/-
  T330 piece 2803. found/Pnp2803 -- H67 path (i), piece K6f-22a: the counted sets depend on f only through its values.
  The fixed seeds of approx_rounds (Pnp2658) are chosen for one table f. For one circuit per length they must work
  for every table at once. The counted set Sx f R l w q only sees f at the points of q: rightAll f ys V equals
  rightB ys (ys.map f) V, where rightB reads the values from a bit list (rightAll_B), and idxL respects pointwise
  equal tests (idxL_congr). So Sx f R l w q = SxB R l w (q, (q.1 ++ [q.2]).map f) (Sx_B). The seeds can then be
  chosen once for the list of all pairs (q, b) with b a bit list of the right length; that list is longer by a
  factor 2^(t0+1), which only adds t0 + 1 to the seed exponent.
    * rightB, rightAll_B, idxL_congr, SxB, Sx_B, len_map'.
  CIC dependence: none.
-/
import found.Pnp2802
namespace Found.Pnp2803
set_option autoImplicit false
open Found.Pnp2512 (NG)
open Found.Pnp2607 (rightAll)
open Found.Pnp2600 (votes)
open Found.Pnp2656 (idxL)
open Found.Pnp2654 (dumL)

/-- The right-at-all-points test with the table values given as a bit list. -/
def rightB : List (List Bool) -> List Bool -> Prod (List NG) Nat -> Bool
  | [], _, _ => true
  | _ :: _, [], _ => true
  | y :: ys, b :: bs, V => !(xor (votes y V) b) && rightB ys bs V

theorem rightAll_B (f : List Bool -> Bool) (V : Prod (List NG) Nat) : forall ys : List (List Bool),
    rightAll f ys V = rightB ys (ys.map f) V
  | [] => rfl
  | y :: ys => by
    show (!(xor (votes y V) (f y)) && rightAll f ys V) = (!(xor (votes y V) (f y)) && rightB ys (ys.map f) V)
    rw [rightAll_B f V ys]

theorem idxL_congr {A : Type} (w : Nat) (p q : A -> Bool) (h : forall a, p a = q a) : forall (i : Nat) (R : List A),
    idxL w p i R = idxL w q i R
  | _, [] => rfl
  | i, V :: R => by
    show cond (p V) _ _ = cond (q V) _ _
    rw [h V, idxL_congr w p q h (i + 1) R]

/-- The counted set from a point pair and the table values on it. -/
def SxB (R : List (Prod (List NG) Nat)) (l w : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) :
    List (List Bool) :=
  dumL (idxL w (rightB (qb.1.1 ++ [qb.1.2]) qb.2) 0 R) l w

/-- **The counted set sees the table only on the points.** -/
theorem Sx_B (f : List Bool -> Bool) (R : List (Prod (List NG) Nat)) (l w : Nat) (q : Prod (List (List Bool)) (List Bool)) :
    Found.Pnp2658.Sx f R l w q = SxB R l w (q, (q.1 ++ [q.2]).map f) := by
  show dumL (idxL w (rightAll f (q.1 ++ [q.2])) 0 R) l w = dumL (idxL w (rightB (q.1 ++ [q.2]) ((q.1 ++ [q.2]).map f)) 0 R) l w
  rw [idxL_congr w _ _ (rightAll_B f · (q.1 ++ [q.2])) 0 R]

theorem len_map' (f : List Bool -> Bool) : forall ys : List (List Bool), (ys.map f).length = ys.length
  | [] => rfl
  | _ :: ys => congrArg Nat.succ (len_map' f ys)

end Found.Pnp2803

#print axioms Found.Pnp2803.rightAll_B
#print axioms Found.Pnp2803.idxL_congr
#print axioms Found.Pnp2803.Sx_B
#print axioms Found.Pnp2803.len_map'
