/-
  T330 generated piece Sl3558 (gen_seedless.py from found/Pnp3558, seedless count of Pnp3613/Pnp3614). found/Sl3558 -- H67 route (i), step 8f-5b-4f: the string fold of the final phase is the table scan.
  encSt u Q t writes a scan state t = (s, y) of Pnp3556 as the string stF of Pnp3557. Folding the string step hFs over
  table bits from encSt u Q t is encSt u Q of the fold foldY with the vote circuit toV L u when |u| = L (foldS_hFs);
  over the whole table it reports the point firstD f (toV L u) d (allBits k) of the gap argument (Pnp2640) with its table
  value, when d is a point of length k (scan_first, scan_bit).
    * encSt, foldS_hFs, scan_res, memB_all, scan_first, scan_bit.
  CIC dependence: none.
-/
import found.Sl3557
import found.Pnp3614
namespace Found.Sl3558
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL)
open Found.Pnp2632 (pairsOf)
open Found.Pnp3366 (foldS)
open Found.Pnp3384 (nxR)
open Found.Owf305 (bitv)
open Found.Pnp3555 (scS scF resP resB memB)
open Found.Sl3556 (scY foldY)
open Found.Sl3557 (stF hFs hFs_val)

/-- a scan state as a string. -/
def encSt (u Q : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) : List Bool :=
  stF u t.2 (tr (bitv t.1.1)) t.1.2.1 [t.1.2.2.1] [t.1.2.2.2] Q

/-- **the string fold is the scan.** -/
theorem foldS_hFs (dd : List Bool) (L : Nat) (u Q : List Bool) (hu : u.length = L) :
    forall (bs : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)),
      foldS (hFs dd) (encSt u Q t) bs = encSt u Q (foldY (Found.Pnp2665.toV L u) dd nxR t bs)
  | [], _ => rfl
  | b :: bs, t => by
    show foldS (hFs dd) (hFs dd (b :: encSt u Q t)) bs = encSt u Q (foldY (Found.Pnp2665.toV L u) dd nxR (scY (Found.Pnp2665.toV L u) dd nxR t b) bs)
    have e : hFs dd (b :: encSt u Q t) = encSt u Q (scY (Found.Pnp2665.toV L u) dd nxR t b) :=
      hFs_val dd L b u t.2 t.1.2.1 t.1.1 t.1.2.2.1 t.1.2.2.2 Q hu
    rw [e]
    exact foldS_hFs dd L u Q hu bs _

/-- the reported point of the whole scan. -/
theorem scan_res (dd : List Bool) (L : Nat) (u Q : List Bool) (hu : u.length = L) (f : List Bool -> Bool) (k : Nat)
    (p0 : List Bool) (b0 c0 : Bool) :
    foldS (hFs dd) (encSt u Q ((false, p0, b0, c0), nthL (allBits k) 0)) ((allBits k).map f) =
      encSt u Q (scF (Found.Pnp2665.toV L u) dd (false, p0, b0, c0) (pairsOf f (allBits k)),
        (foldY (Found.Pnp2665.toV L u) dd nxR ((false, p0, b0, c0), nthL (allBits k) 0) ((allBits k).map f)).2) := by
  rw [foldS_hFs dd L u Q hu, <- Found.Sl3556.foldY_all (Found.Pnp2665.toV L u) dd f k (false, p0, b0, c0)]

/-- an entry of a list is a member. -/
theorem memB_nth : forall (l : List (List Bool)) (i : Nat), i < l.length -> memB (nthL l i) l = true
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => by
    show (Found.Pnp1293.beqL a a || memB a l) = true
    rw [Found.Pnp1293.beqL_self]; rfl
  | a :: l, i + 1, h => by
    show (Found.Pnp1293.beqL a (nthL l i) || memB (nthL l i) l) = true
    rw [memB_nth l i (Nat.lt_of_succ_lt_succ h)]
    cases Found.Pnp1293.beqL a (nthL l i) <;> rfl

/-- every point of length k is in allBits k. -/
theorem memB_all (d : List Bool) : memB d (allBits d.length) = true := by
  have h := memB_nth (allBits d.length) (Found.Pnp2260.valF d)
    (by rw [Found.Pnp2269.len_allB]; exact Found.Pnp2269.val_lt d)
  rw [Found.Pnp2269.nth_val] at h
  exact h

/-- **the whole scan reports firstD.** -/
theorem scan_first (dd : List Bool) (L : Nat) (u : List Bool) (f : List Bool -> Bool) (k : Nat) (p0 : List Bool) (b0 c0 : Bool) :
    resP dd (scF (Found.Pnp2665.toV L u) dd (false, p0, b0, c0) (pairsOf f (allBits k))) =
      Found.Pnp2640.firstD f (Found.Pnp2665.toV L u) dd (allBits k) :=
  (Found.Pnp3555.fold_first (Found.Pnp2665.toV L u) dd f (allBits k) p0 b0 c0).1

/-- **and its table value, when d is a point of length k.** -/
theorem scan_bit (dd : List Bool) (L : Nat) (u : List Bool) (f : List Bool -> Bool) (p0 : List Bool) (b0 c0 : Bool) :
    resB (scF (Found.Pnp2665.toV L u) dd (false, p0, b0, c0) (pairsOf f (allBits dd.length))) =
      f (resP dd (scF (Found.Pnp2665.toV L u) dd (false, p0, b0, c0) (pairsOf f (allBits dd.length)))) :=
  Found.Pnp3555.fold_bit (Found.Pnp2665.toV L u) dd f (allBits dd.length) p0 b0 c0 (memB_all dd)

end Found.Sl3558

#print axioms Found.Sl3558.foldS_hFs
#print axioms Found.Sl3558.scan_res
#print axioms Found.Sl3558.memB_nth
#print axioms Found.Sl3558.memB_all
#print axioms Found.Sl3558.scan_first
#print axioms Found.Sl3558.scan_bit
