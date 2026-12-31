/-
  T330 generated piece Sl3386 (gen_seedless.py from found/Pnp3386, seedless count of Pnp3613/Pnp3614). found/Sl3386 -- H67 route (i), near-linear decider, step (c4g-3): the loop of steps is the scan.
  Feeding the table bits one by one to stepH of Pnp3385 (foldS of Pnp3366) from the state stS bc by y C it gives the
  state of the scan scanP of Pnp3368 that compares candidate counts: its best count, its best point and its current point,
  with the same context and items (fold_scan). The candidate of y and b is (count of P ++ [(y, b)], y), and the next point
  is nxR of Pnp3384.
    * candN, pick_eq, fold_scan.
  CIC dependence: none.
-/
import found.Sl3385
import found.Pnp3366
import found.Pnp3614
namespace Found.Sl3386
set_option autoImplicit false
open Found.Pnp614 (cList)
open Found.Pnp3366 (foldS)
open Found.Pnp3368 (scanP pickA)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3384 (nxR)
open Found.Sl3385 (stS stepH stepH_val)
open Found.Pnp3112 (seedL)
open Found.Pnp2646 (cntB)

/-- the candidate of the point y and the bit b, compared by its count. -/
def candN (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y : List Bool) (b : Bool) :
    Prod Nat (List Bool) := (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M, y)

theorem pick_eq (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (bc : Nat)
    (by_ y : List Bool) (b : Bool) :
    pickA (fun p : Prod Nat (List Bool) => p.1) (bc, by_) (candN n L l M hh g P y b) =
      (cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) bc
          (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M),
        cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) by_ y) := by
  show cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) (bc, by_)
    (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M, y) = _
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => rfl
  | false => rfl

/-- **the loop of steps is the scan of the counts.** -/
theorem fold_scan (n L l hh M : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) :
    forall (bs : List Bool) (bc : Nat) (by_ y : List Bool),
    foldS stepH (stS bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))) bs =
      stS (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((bc, by_), y) bs).1.1
        (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((bc, by_), y) bs).1.2
        (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((bc, by_), y) bs).2
        (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M))
  | [], _, _, _ => rfl
  | b :: bs, bc, by_, y => by
    show foldS stepH (stepH (b :: stS bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)))) bs = _
    rw [stepH_val]
    rw [fold_scan n L l hh M g P bs]
    show _ = stS (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR
      (pickA (fun p : Prod Nat (List Bool) => p.1) (bc, by_) (candN n L l M hh g P y b), nxR y) bs).1.1
      (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR
      (pickA (fun p : Prod Nat (List Bool) => p.1) (bc, by_) (candN n L l M hh g P y b), nxR y) bs).1.2
      (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR
      (pickA (fun p : Prod Nat (List Bool) => p.1) (bc, by_) (candN n L l M hh g P y b), nxR y) bs).2 _ _
    rw [pick_eq n L l M hh g P bc by_ y b]

end Found.Sl3386

#print axioms Found.Sl3386.pick_eq
#print axioms Found.Sl3386.fold_scan
