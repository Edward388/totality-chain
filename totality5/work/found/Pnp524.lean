/-
  T330 piece 524. found/Pnp524 -- the counting algorithm with the branching base (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; every level restricts and
  splits into regions, and after the last level each region is one bottom formula under its region
  CNF, counted by the branching search of Pnp336).

  cntT is Pnp511.cntS with the base Pnp523.cnt0 at depth 1, whose star set is chosen by S0. For
  selectors with values in UM (L n) (D n) and n = L n + D n, cntT counts the satisfying assignments
  of every layered circuit on the variables below n (cntT_count).
    * cntT, cntT_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp523

namespace Found.Pnp524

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
open Found.Pnp523 (cnt0 cnt0_count)

/-- The counting algorithm with the branching base. -/
def cntT (k : Nat) (D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool)
    (S0 : Bool -> Nat -> LC -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, b, f, n => cnt0 k (D n) (S0 b n f) b f
  | t + 1, b, f, n => sumL (fun x => cntT k D S S0 t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f))

theorem cntT_count (k : Nat) (L D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool)
    (S0 : Bool -> Nat -> LC -> List Bool) (hLD : forall n, L n + D n = n)
    (hS : forall t b n f, S t b n f ∈ UM (L n) (D n)) (hS0 : forall b n f, S0 b n f ∈ UM (L n) (D n)) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), Lay (t + 1) b f -> AllT (InS (fun x => x < n)) f ->
      cntT k D S S0 t b f n = cntB (fun a => evC a f) ((BL n).map toF)
  | 0, b, f, n, hl, hI => by
    have e := hLD n
    have hI' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hI
    have h0 := cnt0_count k b f (L n) (D n) hl hI' (S0 b n f) (hS0 b n f)
    rw [e] at h0
    exact h0
  | t + 1, b, f, n, hl, hI => by
    have e := hLD n
    have hI' : AllT (InS (fun x => x < L n + D n)) f := by rw [e]; exact hI
    have h2 := level_count2 k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f)
    rw [e] at h2
    rw [h2]
    show sumL (fun x => cntT k D S S0 t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f)) = _
    exact sum_congr _ _ _ (fun x hx =>
      (cntT_count k L D S S0 hLD hS hS0 t b (NX k t b f x) (stars x.1.1)
        (lay_NX k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f) x hx)
        (nx_inS k t b f (L n) (D n) hl hI' (S t b n f) (hS t b n f) x hx)).trans
      (Found.Pnp480.cnt_map _ toF _))

end Found.Pnp524

#print axioms Found.Pnp524.cntT_count
