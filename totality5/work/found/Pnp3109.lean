/-
  T330 piece 3109. found/Pnp3109 -- H67 route (i), MagU piece MU3c-26a: the chosen point depends only on the point list.
  If the queries made in the context of the current value y do not read its count y.1 (hq: two values with the same
  point list give the same query), then the counts of all candidates are the same for y and for (0, y.2)
  (cntOf_congr, from mapB_congr), so the least-count choice is the same (amin_congr), and the chosen point is a
  function of the point list read back to front (stepOf, hst_of, using revL_revL). This is the remaining hypothesis
  of loop_rounds (Pnp3108), so under hq the loop computes iterP rounds with no further assumption (loop_rounds_q).
    * mapB_congr, aminA_congr, amin_congr, cntOf_congr, revL_app, revL_revL, stepOf, hst_of, loop_rounds_q.
  CIC dependence: none.
-/
import found.Pnp3108
namespace Found.Pnp3109
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin aminA)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3037 (mapB)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3100 (cntOf)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL loop_rounds)

variable {P : Ty}

theorem mapB_congr (f g : List Bool -> Bool) (h : forall x, f x = g x) : forall l : List (List Bool), mapB f l = mapB g l
  | [] => rfl
  | x :: l => by
    show f x :: mapB f l = g x :: mapB g l
    rw [h x, mapB_congr f g h l]

theorem aminA_congr {X : Type} (A B : X -> Nat) (h : forall x, A x = B x) : forall (l : List X) (b : X),
    aminA A b l = aminA B b l
  | [], _ => rfl
  | y :: l, b => by
    show aminA A (cond (Nat.ble (A b) (A y)) b y) l = aminA B (cond (Nat.ble (B b) (B y)) b y) l
    rw [h b, h y]
    exact aminA_congr A B h l _

theorem amin_congr {X : Type} (A B : X -> Nat) (h : forall x, A x = B x) (d : X) : forall l : List X,
    amin A d l = amin B d l
  | [] => rfl
  | y :: l => aminA_congr A B h l y

/-- the queries in the context of a value do not read its count. -/
def QIgn (qf : List Bool -> List Bool) (cR : List Bool) : Prop :=
  forall (y1 y2 : Ty.D (CT (.list P))), y1.2 = y2.2 -> forall y' x : List Bool,
    qf (enc (enc (enc (cV (vc (CT (.list P)) y1)) cR) y') (enc x [])) =
      qf (enc (enc (enc (cV (vc (CT (.list P)) y2)) cR) y') (enc x []))

theorem cntOf_congr (qf : List Bool -> List Bool) (cR : List Bool) (hq : QIgn (P := P) qf cR) (xs : List (List Bool))
    (y1 y2 : Ty.D (CT (.list P))) (he : y1.2 = y2.2) (y' : List Bool) :
    cntOf qf (enc (cV (vc (CT (.list P)) y1)) cR) xs y' = cntOf qf (enc (cV (vc (CT (.list P)) y2)) cR) xs y' :=
  congrArg Found.Pnp3030.cntL (mapB_congr _ _ (fun x => congrArg Found.Pnp2676.HitL (hq y1 y2 he y' x)) xs)

theorem revL_app {X : Type} (a : X) : forall l : List X, revL (l ++ [a]) = a :: revL l
  | [] => rfl
  | b :: l => by
    show revL (l ++ [a]) ++ [b] = a :: (revL l ++ [b])
    rw [revL_app a l]
    rfl

theorem revL_revL {X : Type} : forall l : List X, revL (revL l) = l
  | [] => rfl
  | a :: l => by
    show revL (revL l ++ [a]) = a :: l
    rw [revL_app, revL_revL l]

/-- the chosen point as a function of the point list read back to front. -/
def stepOf (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (ps : List (Ty.D P)) : Ty.D P :=
  pnt (amin (cntOf qf (enc (cV (vc (CT (.list P)) ((0 : Nat), revL ps))) cR) xs) d ys)

/-- **the remaining hypothesis of loop_rounds from the form of the queries.** -/
theorem hst_of (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (hq : QIgn (P := P) qf cR) (y : Ty.D (CT (.list P))) :
    pnt (amin (cntOf qf (enc (cV (vc (CT (.list P)) y)) cR) xs) d ys) = stepOf qf pnt xs ys cR d (revL y.2) := by
  exact congrArg pnt (amin_congr _ _ (cntOf_congr qf cR hq xs y (((0 : Nat), revL (revL y.2)) : Ty.D (CT (.list P)))
    (revL_revL y.2).symm) d ys)

/-- **under query independence the loop computes iterP rounds.** -/
theorem loop_rounds_q (qf : List Bool -> List Bool) (pnt : List Bool -> Ty.D P) (xs ys : List (List Bool)) (cR d : List Bool)
    (hne : ys ≠ []) (hq : QIgn (P := P) qf cR) (j : Nat) (y : Ty.D (CT (.list P))) :
    revL (decC (CT (.list P)) (ptOf (iterL (stepR (Fr2 qf (ptL pnt))) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT (.list P)) y)))))).2 =
      iterP (stepOf qf pnt xs ys cR d) j (revL y.2) :=
  loop_rounds qf pnt xs ys cR d hne (stepOf qf pnt xs ys cR d) (hst_of qf pnt xs ys cR d hq) j y

end Found.Pnp3109

#print axioms Found.Pnp3109.mapB_congr
#print axioms Found.Pnp3109.aminA_congr
#print axioms Found.Pnp3109.amin_congr
#print axioms Found.Pnp3109.cntOf_congr
#print axioms Found.Pnp3109.revL_app
#print axioms Found.Pnp3109.revL_revL
#print axioms Found.Pnp3109.hst_of
#print axioms Found.Pnp3109.loop_rounds_q
