/-
  T330 generated piece Sl3437 (gen_seedless.py from found/Pnp3437, seedless count of Pnp3613/Pnp3614). found/Sl3437 -- H67 route (i), near-linear decider, step (c4g-14c-2): the loop of six-field steps
  is the scan with the table bit.
  The candidate of the point y and the table bit b is now ((count, y), [b]) (cand6), compared by its count. Feeding the
  table bits to stepH6 of Pnp3436 from the state stT bc by y C it (enc bb []) gives the state of this scan (fold6).
  Forgetting the bit, the scan is the count scan of Pnp3386 (scan6_proj), so the best point is still the round's
  choice.
    * cand6, pick6_eq, fold6, scan6_proj.
  CIC dependence: none.
-/
import found.Sl3436
import found.Sl3386
import found.Pnp3614
namespace Found.Sl3437
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp614 (cList)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3384 (nxR)
open Found.Pnp3112 (seedL)
open Found.Pnp2646 (cntB)
open Found.Pnp3366 (foldS)
open Found.Pnp3368 (pickA scanP)
open Found.Sl3386 (candN)
open Found.Sl3436 (stT stepH6 stepH6_val)

/-- the candidate with its table bit. -/
def cand6 (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y : List Bool) (b : Bool) :
    Prod (Prod Nat (List Bool)) (List Bool) := (candN n L l M hh g P y b, [b])

theorem pick6_eq (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (bc : Nat)
    (by_ bb y : List Bool) (b : Bool) :
    pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((bc, by_), bb) (cand6 n L l M hh g P y b) =
      ((cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M), cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) by_ y), cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) bb [b]) := by
  show cond (Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) ((bc, by_), bb) (((cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M), y), [b]) = _
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => rfl
  | false => rfl

/-- **the loop of six-field steps is the scan with the table bit.** -/
theorem fold6 (n L l hh M : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) :
    forall (bs : List Bool) (bc : Nat) (by_ bb y : List Bool),
    foldS stepH6 (stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb [])) bs =
      stT (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((bc, by_), bb), y) bs).1.1.1 (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((bc, by_), bb), y) bs).1.1.2 (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((bc, by_), bb), y) bs).2
        (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((bc, by_), bb), y) bs).1.2 [])
  | [], _, _, _, _ => rfl
  | b :: bs, bc, by_, bb, y => by
    show foldS stepH6 (stepH6 (b :: stT bc by_ y (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc bb []))) bs = _
    rw [stepH6_val]
    rw [fold6 n L l hh M g P bs]
    show _ = stT (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
        (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((bc, by_), bb) (cand6 n L l M hh g P y b), nxR y) bs).1.1.1
      (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
        (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((bc, by_), bb) (cand6 n L l M hh g P y b), nxR y) bs).1.1.2
      (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
        (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((bc, by_), bb) (cand6 n L l M hh g P y b), nxR y) bs).2 _ _
      (enc (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
        (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((bc, by_), bb) (cand6 n L l M hh g P y b), nxR y) bs).1.2 [])
    rw [pick6_eq n L l M hh g P bc by_ bb y b]

theorem pick6_proj (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (a : Prod (Prod Nat (List Bool)) (List Bool))
    (y : List Bool) (b : Bool) :
    (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) a (cand6 n L l M hh g P y b)).1 =
      pickA (fun p : Prod Nat (List Bool) => p.1) a.1 (candN n L l M hh g P y b) := by
  show (cond (Nat.ble a.1.1 (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) a (((cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M), y), [b])).1 = cond (Nat.ble a.1.1 (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M)) a.1 ((cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M), y)
  cases Nat.ble a.1.1 (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => rfl
  | false => rfl

/-- **forgetting the bit, the scan is the count scan.** -/
theorem scan6_proj (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) :
    forall (bs : List Bool) (a : Prod (Prod Nat (List Bool)) (List Bool)) (y : List Bool),
      ((scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (a, y) bs).1.1, (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (a, y) bs).2) = scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR (a.1, y) bs
  | [], _, _ => rfl
  | b :: bs, a, y => by
    show ((scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) a (cand6 n L l M hh g P y b), nxR y) bs).1.1,
      (scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) a (cand6 n L l M hh g P y b), nxR y) bs).2) =
      scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR (pickA (fun p : Prod Nat (List Bool) => p.1) a.1 (candN n L l M hh g P y b), nxR y) bs
    rw [scan6_proj n L l M hh g P bs, pick6_proj]

end Found.Sl3437

#print axioms Found.Sl3437.pick6_eq
#print axioms Found.Sl3437.fold6
#print axioms Found.Sl3437.pick6_proj
#print axioms Found.Sl3437.scan6_proj
