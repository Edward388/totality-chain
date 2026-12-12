/-
  T330 piece 511. found/Pnp511 -- the counting algorithm with a star set chosen per circuit (route
  W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the star set of each call
  is chosen from the circuit of that call, so that it can be the least loaded one of Pnp473).

  cntS is cntFast (Pnp508) with the star set S t b n f of the call on f with n variables in place of a
  star set depending on n only. For every selector with S t b n f ∈ UM (L n) (D n) and n = L n + D n,
  cntS counts the satisfying assignments of every layered circuit on the variables below n
  (cntS_count).
    * cntS, cntS_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp510

namespace Found.Pnp511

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
open Found.Pnp491 (NX lay_NX level_count2)
open Found.Pnp494 (nx_inS)
open Found.Pnp506 (leafF)
open Found.Pnp508 (none0 base_eq)

/-- The counting algorithm with the fast base and a star set chosen per circuit. -/
def cntS (k : Nat) (D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => dtCnt n (seqT (leafF f) (lvD f) none0) none0
  | t + 1, b, f, n => sumL (fun x => cntS k D S t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f))

theorem cntS_count (k : Nat) (L D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool) (hLD : forall n, L n + D n = n)
    (hS : forall t b n f, S t b n f ∈ UM (L n) (D n)) : forall (t : Nat) (b : Bool) (f : LC) (n : Nat),
    Lay (t + 1) b f -> AllT (InS (fun x => x < n)) f ->
    cntS k D S t b f n = cntB (fun a => evC a f) ((BL n).map toF)
  | 0, _, f, n, _, hI => base_eq f n hI
  | t + 1, b, f, n, hl, hI => by
    have e := hLD n
    have hI' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hI
    have h2 := level_count2 k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f)
    rw [e] at h2
    rw [h2]
    show sumL (fun x => cntS k D S t b (NX k t b f x) (stars x.1.1)) (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f)) = _
    exact sum_congr _ _ _ (fun x hx =>
      (cntS_count k L D S hLD hS t b (NX k t b f x) (stars x.1.1)
        (lay_NX k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f) x hx)
        (nx_inS k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f) x hx)).trans
      (Found.Pnp480.cnt_map _ toF _))

end Found.Pnp511

#print axioms Found.Pnp511.cntS_count
