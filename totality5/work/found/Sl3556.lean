/-
  T330 generated piece Sl3556 (gen_seedless.py from found/Pnp3556, seedless count of Pnp3613/Pnp3614). found/Sl3556 -- H67 route (i), step 8f-5b-4d: the table scan reading only the table bits.
  The final phase folds its step over the table bits alone, so the scan state also carries the current point, and the
  step moves it to the next point by nx (scY, foldY). Along a list whose consecutive entries are steps of nx (Pnp3368
  Chain), started at its first entry, this fold over the bits f y is the scan scF of Pnp3555 over the pairs (y, f y)
  (foldY_eq); for allBits k and nxR (Pnp3387 chain_allR) the scan over the whole table is the scan over all points
  (foldY_all).
    * scY, foldY, foldY_eq, foldY_list, foldY_all.
  CIC dependence: none.
-/
import found.Pnp3555
import found.Sl3387
import found.Pnp3614
namespace Found.Sl3556
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL)
open Found.Pnp2632 (pairsOf)
open Found.Pnp3368 (Chain)
open Found.Pnp3384 (nxR)
open Found.Pnp3555 (scS scF)

/-- one step on a table bit: scan the current point with the bit, then move to the next point. -/
def scY (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (nx : List Bool -> List Bool)
    (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) (b : Bool) :
    Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool) :=
  (scS V d t.1 (t.2, b), nx t.2)

/-- the fold over the table bits. -/
def foldY (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (nx : List Bool -> List Bool) :
    Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool) -> List Bool ->
      Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)
  | t, [] => t
  | t, b :: bs => foldY V d nx (scY V d nx t b) bs

/-- **along a chain, the fold over the bits is the scan over the pairs.** -/
theorem foldY_eq (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (nx : List Bool -> List Bool) (f : List Bool -> Bool) :
    forall (ys : List (List Bool)) (y : List Bool) (s : Prod Bool (Prod (List Bool) (Prod Bool Bool))),
      Chain nx (y :: ys) -> (foldY V d nx (s, y) ((y :: ys).map f)).1 = scF V d s (pairsOf f (y :: ys))
  | [], _, _, _ => rfl
  | y' :: ys, y, s, h => by
    show (foldY V d nx (scS V d s (y, f y), nx y) ((y' :: ys).map f)).1 = scF V d (scS V d s (y, f y)) (pairsOf f (y' :: ys))
    rw [h.1]
    exact foldY_eq V d nx f ys y' _ h.2

/-- the same for any chain, started at its first entry. -/
theorem foldY_list (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (nx : List Bool -> List Bool) (f : List Bool -> Bool)
    (s : Prod Bool (Prod (List Bool) (Prod Bool Bool))) :
    forall l : List (List Bool), Chain nx l -> (foldY V d nx (s, nthL l 0) (l.map f)).1 = scF V d s (pairsOf f l)
  | [], _ => rfl
  | y :: ys, h => foldY_eq V d nx f ys y s h

/-- **the scan over the whole table is the scan over all points.** -/
theorem foldY_all (V : Prod (List Found.Pnp2512.NG) Nat) (d : List Bool) (f : List Bool -> Bool) (k : Nat)
    (s : Prod Bool (Prod (List Bool) (Prod Bool Bool))) :
    (foldY V d nxR (s, nthL (allBits k) 0) ((allBits k).map f)).1 = scF V d s (pairsOf f (allBits k)) :=
  foldY_list V d nxR f s (allBits k) (Found.Sl3387.chain_allR k)

end Found.Sl3556

#print axioms Found.Sl3556.foldY_eq
#print axioms Found.Sl3556.foldY_list
#print axioms Found.Sl3556.foldY_all
