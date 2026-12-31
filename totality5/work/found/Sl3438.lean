/-
  T330 generated piece Sl3438 (gen_seedless.py from found/Pnp3438, seedless count of Pnp3613/Pnp3614). found/Sl3438 -- H67 route (i), near-linear decider, step (c4g-14c-3): the bit of the best point.
  A property kept by the pick and true of every candidate cand y (f y) holds of the best of a scan over the table bits
  f y along a chain of points (pick_R, scan_inv). For the scan with the table bit of Pnp3437, started from the count
  M + 1 above every count, the first candidate always wins (first6), so after the scan over the bits of all points of
  length k the bit field of the best is the table bit of its point, and its count is at most M (best_bit).
    * pick_R, scan_inv, first6, R6, best_chain, best_bit.
  CIC dependence: none.
-/
import found.Sl3437
import found.Sl3387
import found.Pnp3614
namespace Found.Sl3438
set_option autoImplicit false
open Found.Pnp2646 (cntB cntB_le)
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL len_allB)
open Found.Pnp3368 (scanP pickA Chain)
open Found.Pnp3384 (nxR)
open Found.Sl3386 (candN)
open Found.Sl3387 (chain_allR)
open Found.Sl3437 (cand6 pick6_eq)

theorem pick_R {X : Type} (A : X -> Nat) (R : X -> Prop) (a c : X) (ha : R a) (hc : R c) : R (pickA A a c) := by
  show R (cond (Nat.ble (A a) (A c)) a c)
  cases Nat.ble (A a) (A c) with
  | true => exact ha
  | false => exact hc

/-- **a property of every candidate holds of the best of the scan.** -/
theorem scan_inv {X Y : Type} (A : X -> Nat) (cand : Y -> Bool -> X) (nx : Y -> Y) (f : Y -> Bool) (R : X -> Prop)
    (hc : forall y, R (cand y (f y))) :
    forall (ys : List Y) (a : X) (y : Y), Chain nx (y :: ys) -> R a ->
      R (scanP (pickA A) cand nx (a, y) ((y :: ys).map f)).1
  | [], a, y, _, ha => pick_R A R a (cand y (f y)) ha (hc y)
  | y' :: ys, a, y, hch, ha => by
    show R (scanP (pickA A) cand nx (pickA A a (cand y (f y)), nx y) ((y' :: ys).map f)).1
    rw [hch.1]
    exact scan_inv A cand nx f R hc ys _ y' hch.2 (pick_R A R a (cand y (f y)) ha (hc y))

section
variable (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool))

/-- the first candidate wins against the start count M + 1. -/
theorem first6 (by0 bb0 y : List Bool) (b : Bool) :
    pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((M + 1, by0), bb0) (cand6 n L l M hh g P y b) = cand6 n L l M hh g P y b := by
  rw [pick6_eq n L l M hh g P (M + 1) by0 bb0 y b,
    Found.Pnp992.ble_false (M + 1) (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) (Nat.succ_le_succ (cntB_le _ M))]
  rfl

/-- the bit field is the table bit of the point, and the count is at most M. -/
def R6 (f : List Bool -> Bool) (M : Nat) (x : Prod (Prod Nat (List Bool)) (List Bool)) : Prop := x.2 = [f x.1.2] /\ x.1.1 <= M

theorem r6_cand (f : List Bool -> Bool) (y : List Bool) : R6 f M (cand6 n L l M hh g P y (f y)) :=
  ⟨rfl, cntB_le _ M⟩

theorem best_chain (f : List Bool -> Bool) (by0 bb0 : List Bool) : forall (ys : List (List Bool)) (y : List Bool),
    Chain nxR (y :: ys) ->
    R6 f M (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((M + 1, by0), bb0), y) ((y :: ys).map f)).1
  | [], y, _ => by
    show R6 f M (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((M + 1, by0), bb0) (cand6 n L l M hh g P y (f y)))
    rw [first6]
    exact r6_cand n L l M hh g P f y
  | y' :: ys, y, hch => by
    show R6 f M (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
      (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((M + 1, by0), bb0) (cand6 n L l M hh g P y (f y)), nxR y) ((y' :: ys).map f)).1
    rw [first6, hch.1]
    exact scan_inv (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) (cand6 n L l M hh g P) nxR f (R6 f M)
      (fun z => r6_cand n L l M hh g P f z) ys _ y' hch.2 (r6_cand n L l M hh g P f y)

/-- **after the scan over all points, the bit field of the best is the table bit of its point.** -/
theorem best_bit (f : List Bool -> Bool) (k : Nat) (by0 bb0 : List Bool) :
    R6 f M (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((M + 1, by0), bb0), nthL (allBits k) 0) ((allBits k).map f)).1 := by
  have hc := chain_allR k
  have hl := len_allB k
  revert hc hl
  cases allBits k with
  | nil =>
    intro _ hl
    have h1 := Found.Pnp2549.one_le_pow2 k
    rw [<- hl] at h1
    exact absurd h1 (Nat.not_succ_le_zero 0)
  | cons y ys =>
    intro hc _
    exact best_chain n L l M hh g P f by0 bb0 ys y hc
end

end Found.Sl3438

#print axioms Found.Sl3438.pick_R
#print axioms Found.Sl3438.scan_inv
#print axioms Found.Sl3438.first6
#print axioms Found.Sl3438.r6_cand
#print axioms Found.Sl3438.best_chain
#print axioms Found.Sl3438.best_bit
