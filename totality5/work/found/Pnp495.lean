/-
  T330 piece 495. found/Pnp495 -- the counting algorithm over all levels is correct (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3: the #SAT algorithm for
  layered circuits reduces the depth level by level over the regions of one star set per level).

  Fix the width parameter k and, for every number of variables n, a split n = L n + D n and a star
  set U n in UM (L n) (D n). cntRec t b f n counts a circuit of depth t + 1 on n variables: at depth
  one by listing all assignments, and at depth t + 2 by summing cntRec t over the regions x of the
  star set U n of the next-level circuits NX x on stars x variables. For every layered circuit f of
  depth t + 1 on the variables below n, cntRec t b f n is the number of satisfying assignments of f
  among the bit lists of length n (cnt_rec).
    * cntRec;
    * cnt_rec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp494
import found.Pnp366
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp391
import found.Pnp439
import found.Pnp461
import found.Pnp471
import found.Pnp472
import found.Pnp478
import found.Pnp481
import found.Pnp485
import found.Pnp491

namespace Found.Pnp495

open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp)
open Found.Pnp478 (cntB sumL)
open Found.Pnp481 (toF)
open Found.Pnp485 (sum_congr)
open Found.Pnp491 (NX lay_NX level_count2)
open Found.Pnp494 (nx_inS)

/-- The counting algorithm: depth t + 1 on n variables. -/
def cntRec (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => cntB (fun a => evC a f) ((BL n).map toF)
  | t + 1, b, f, n => sumL (fun x => cntRec k D U t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (U n))

/-- The algorithm counts the satisfying assignments. -/
theorem cnt_rec (k : Nat) (L D : Nat -> Nat) (U : Nat -> List Bool) (hLD : forall n, L n + D n = n)
    (hU : forall n, U n ∈ UM (L n) (D n)) : forall (t : Nat) (b : Bool) (f : LC) (n : Nat),
    Lay (t + 1) b f -> AllT (InS (fun x => x < n)) f ->
    cntRec k D U t b f n = cntB (fun a => evC a f) ((BL n).map toF)
  | 0, _, _, _, _, _ => rfl
  | t + 1, b, f, n, hl, hS => by
    have e := hLD n
    have hS' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hS
    have h2 := level_count2 k t b f (L n) (D n) hl hS' (U n) (hU n)
    rw [e] at h2
    rw [h2]
    show sumL (fun x => cntRec k D U t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (U n)) = _
    exact sum_congr _ _ _ (fun x hx =>
      (cnt_rec k L D U hLD hU t b (NX k t b f x) (stars x.1.1)
        (lay_NX k t b f (L n) (D n) hl hS' (U n) (hU n) x hx)
        (nx_inS k t b f (L n) (D n) hl hS' (U n) (hU n) x hx)).trans
      (Found.Pnp480.cnt_map _ toF _))

end Found.Pnp495

#print axioms Found.Pnp495.cnt_rec
