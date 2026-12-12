/-
  T330 piece 634. found/Pnp634 -- the counting algorithm with the star sets given from outside
  (route W, algorithmic side: separating the choice of the star sets from the count).

  Pnp600.cntQS chooses at every level the star set selQ, a minimum over all star sets: as a
  program that choice alone would cost more than 2^n. cntQG takes the choice as a parameter ch;
  it is exact for every choice of star sets in UM (L n) (D n) (cntQG_count), and with the choice
  chS of selQ it is cntQS (cntQS_eqG), its work workQG is workQS (workQS_eqG). So the count needs
  no search for a good star set; only the work bound (Pnp603.work_leQ) uses the choice chS. A
  nondeterministic program can guess the star sets, and every guess gives the exact count.
    * cntQG, workQG, chS;
    * sumQT_eq, cntQS_eqG, workQS_eqG, cntQG_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp609
import found.Pnp603

namespace Found.Pnp634

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp365 (get vecFrom len_vec)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp439 (BL)
open Found.Pnp461 (pre)
open Found.Pnp471 (UM fill)
open Found.Pnp478 (sumL)
open Found.Pnp506 (resp_evC)
open Found.Pnp335 (cmp)
open Found.Pnp522 (cntN)
open Found.Pnp526 (costN)
open Found.Pnp591 (sumQT sumQT_count)
open Found.Pnp596 (selQ selQ_mem)
open Found.Pnp598 (nxQ layerQ)
open Found.Pnp599 (leaf_bridge split_fill)
open Found.Pnp600 (cntQS stars_le pre_inS base_cnt)
open Found.Pnp603 (workQS)
open Found.Pnp609 (sumQT_mono0)

/-- The count with the star sets chosen by ch (ch t b f n is used at level t + 1). -/
def cntQG (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => cntN n [] f
  | t + 1, b, f, n => sumL (fun bs => sumQT (fun Ts s => cntQG k fuel L D ch t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n))

/-- The work with the star sets chosen by ch. -/
def workQG (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => costN n [] f
  | t + 1, b, f, n => sumL (fun bs => sumQT (fun Ts s => workQG k fuel L D ch t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n))

/-- The choice of Pnp600: the star set with the fewest leaves. -/
def chS (k fuel : Nat) (L D : Nat -> Nat) (t : Nat) (b : Bool) (f : LC) (n : Nat) : List Bool :=
  selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)

theorem sumQT_eq (g g' : List DT -> (Nat -> Option Bool) -> Nat) (H : forall Ts r, g Ts r = g' Ts r)
    (k fuel : Nat) (Ds : List DNF) (acc : List DT) (rho : Nat -> Option Bool) :
    sumQT g k fuel Ds acc rho = sumQT g' k fuel Ds acc rho :=
  Nat.le_antisymm (sumQT_mono0 g g' (fun Ts r => Nat.le_of_eq (H Ts r)) k fuel Ds acc rho)
    (sumQT_mono0 g' g (fun Ts r => Nat.le_of_eq (H Ts r).symm) k fuel Ds acc rho)

theorem cntQS_eqG (k fuel : Nat) (L D : Nat -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), cntQS k fuel L D t b f n = cntQG k fuel L D (chS k fuel L D) t b f n
  | 0, _, _, _ => rfl
  | t + 1, b, f, n => by
    show sumL (fun bs => sumQT (fun Ts s => cntQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (chS k fuel L D t b f n) bs))) (BL (D n)) =
      sumL (fun bs => sumQT (fun Ts s => cntQG k fuel L D (chS k fuel L D) t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (chS k fuel L D t b f n) bs))) (BL (D n))
    exact Found.Pnp485.sum_congr _ _ (BL (D n)) (fun bs _ =>
      sumQT_eq _ _ (fun Ts s => cntQS_eqG k fuel L D t b _ _) k fuel _ [] _)

theorem workQS_eqG (k fuel : Nat) (L D : Nat -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), workQS k fuel L D t b f n = workQG k fuel L D (chS k fuel L D) t b f n
  | 0, _, _, _ => rfl
  | t + 1, b, f, n => by
    show sumL (fun bs => sumQT (fun Ts s => workQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (chS k fuel L D t b f n) bs))) (BL (D n)) =
      sumL (fun bs => sumQT (fun Ts s => workQG k fuel L D (chS k fuel L D) t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (chS k fuel L D t b f n) bs))) (BL (D n))
    exact Found.Pnp485.sum_congr _ _ (BL (D n)) (fun bs _ =>
      sumQT_eq _ _ (fun Ts s => workQS_eqG k fuel L D t b _ _) k fuel _ [] _)

/-- Every choice of star sets gives the exact count. -/
theorem cntQG_count (k fuel N : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool)
    (hch : forall t b f n, ch t b f n ∈ UM (L n) (D n)) (hLD : forall n, L n + D n = n) (hfu : N <= fuel) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), n <= N -> Lay t b f -> AllT (InS (fun x => x < n)) f ->
      cntQG k fuel L D ch t b f n = cmp (fun a => evC a f) n (fun _ => none)
  | 0, b, f, n, _, hl, hs => base_cnt n b f hl hs
  | t + 1, b, f, n, hn, hl, hs => by
    have e := split_fill (fun a => evC a f) (resp_evC f) (L n) (D n) _ (hch t b f n)
    rw [hLD n] at e
    show sumL (fun bs => sumQT (fun Ts s => cntQG k fuel L D ch t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) (BL (D n)) = _
    rw [← e]
    refine Found.Pnp485.sum_congr _ _ (BL (D n)) (fun bs _ => ?_)
    refine sumQT_count (fun a => evC a f) (resp_evC f) n _ k fuel (Nat.le_trans hn hfu) (lvD (pre (t + 1) b f)) [] []
      _ (pre_inS n (t + 1) b f hs) True.intro True.intro ?_
    intro sigma Ts _ hF hT
    have hq := layerQ k t n b f hl Ts hT hs sigma hF (fun _ => false)
    have hsn : stars (vecFrom sigma 0 n) <= N := by
      have h1 := stars_le (vecFrom sigma 0 n)
      rw [len_vec] at h1
      exact Nat.le_trans h1 hn
    show cntQG k fuel L D ch t b (nxQ t b f n Ts sigma) (stars (vecFrom sigma 0 n)) = _
    rw [cntQG_count k fuel N L D ch hch hLD hfu t b (nxQ t b f n Ts sigma) (stars (vecFrom sigma 0 n)) hsn hq.1
      (fun D' hD' u hu x hx => (hq.2.1 D' hD' u hu).2.1 x hx)]
    exact leaf_bridge f (nxQ t b f n Ts sigma) n hs sigma (fun c => (layerQ k t n b f hl Ts hT hs sigma hF c).2.2.2)

end Found.Pnp634

#print axioms Found.Pnp634.sumQT_eq
#print axioms Found.Pnp634.cntQS_eqG
#print axioms Found.Pnp634.workQS_eqG
#print axioms Found.Pnp634.cntQG_count
