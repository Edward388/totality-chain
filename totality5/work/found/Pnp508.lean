/-
  T330 piece 508. found/Pnp508 -- the counting algorithm with the fast base is correct (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the depth reduction of
  Pnp495 ending, at depth one, with the tree count of Pnp506 instead of listing all bit lists).

  cntFast is cntRec with the base replaced by the count on the common canonical tree of the leaf
  DNFs, dtCnt n (seqT (leafF f) (lvD f) none) none. On the bottom circuit the two bases agree
  (base_eq, by Pnp506.base_count and Pnp507.cnt_cmp), so cntFast agrees with cntRec on every
  layered circuit on the variables below n (fast_eq) and counts its satisfying assignments
  (fast_count).
    * none0, cntFast, base_eq, fast_eq, fast_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp507

namespace Found.Pnp508

open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp422 (dtCnt)
open Found.Pnp426 (seqT)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp)
open Found.Pnp478 (cntB sumL)
open Found.Pnp481 (toF)
open Found.Pnp485 (sum_congr)
open Found.Pnp491 (NX lay_NX)
open Found.Pnp494 (nx_inS)
open Found.Pnp495 (cntRec cnt_rec)
open Found.Pnp506 (leafF base_count resp_evC)
open Found.Pnp507 (cnt_cmp)

/-- The empty partial assignment. -/
def none0 : Nat -> Option Bool := fun _ => none

/-- The counting algorithm with the fast base. -/
def cntFast (k : Nat) (D : Nat -> Nat) (U : Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => dtCnt n (seqT (leafF f) (lvD f) none0) none0
  | t + 1, b, f, n => sumL (fun x => cntFast k D U t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (U n))

theorem base_eq (f : LC) (n : Nat) (hS : AllT (InS (fun x => x < n)) f) :
    dtCnt n (seqT (leafF f) (lvD f) none0) none0 = cntB (fun a => evC a f) ((BL n).map toF) := by
  rw [base_count n f hS none0, Found.Pnp480.cnt_map]
  exact (cnt_cmp (fun a => evC a f) (resp_evC f) n).symm

theorem fast_eq (k : Nat) (L D : Nat -> Nat) (U : Nat -> List Bool) (hLD : forall n, L n + D n = n)
    (hU : forall n, U n ∈ UM (L n) (D n)) : forall (t : Nat) (b : Bool) (f : LC) (n : Nat),
    Lay (t + 1) b f -> AllT (InS (fun x => x < n)) f -> cntFast k D U t b f n = cntRec k D U t b f n
  | 0, _, f, n, _, hS => base_eq f n hS
  | t + 1, b, f, n, hl, hS => by
    have e := hLD n
    have hS' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hS
    show sumL (fun x => cntFast k D U t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (U n)) =
      sumL (fun x => cntRec k D U t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (U n))
    exact sum_congr _ _ _ (fun x hx =>
      fast_eq k L D U hLD hU t b (NX k t b f x) (stars x.1.1)
        (lay_NX k t b f (L n) (D n) hl hS' (U n) (hU n) x hx)
        (nx_inS k t b f (L n) (D n) hl hS' (U n) (hU n) x hx))

/-- The algorithm with the fast base counts the satisfying assignments. -/
theorem fast_count (k : Nat) (L D : Nat -> Nat) (U : Nat -> List Bool) (hLD : forall n, L n + D n = n)
    (hU : forall n, U n ∈ UM (L n) (D n)) (t : Nat) (b : Bool) (f : LC) (n : Nat)
    (hl : Lay (t + 1) b f) (hS : AllT (InS (fun x => x < n)) f) :
    cntFast k D U t b f n = cntB (fun a => evC a f) ((BL n).map toF) :=
  (fast_eq k L D U hLD hU t b f n hl hS).trans (cnt_rec k L D U hLD hU t b f n hl hS)

end Found.Pnp508

#print axioms Found.Pnp508.base_eq
#print axioms Found.Pnp508.fast_eq
#print axioms Found.Pnp508.fast_count
