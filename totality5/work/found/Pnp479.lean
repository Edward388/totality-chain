/-
  T330 piece 479. found/Pnp479 -- the choice of an assignment, computed, and the count of a
  predicate split by regions (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Section 3, the #SAT algorithm sums over the regions of a fixed star set).

  pmOf k a Ds rho is the region of a, computed as in the proof of Pnp451 cover; it is a listed
  region containing a (pmOf_in). chOf k Ds u a is the choice of a for the star set u: the bits bsOf
  u a and the region pmOf; it lies in grp k Ds d u (chOf_mem), contains a (chOf_in), and is the only
  choice containing a (chOf_eq, by Pnp477 choice_unique). Hence for every list A of assignments and
  every Boolean predicate P,
      sum over x in grp u of #{a in A : P a and x = chOf a} = #{a in A : P a}      (count_split).
    * pmOf, chOf;
    * pmOf_in, chOf_mem, chOf_in, chOf_eq, eqTR_refl, count_split.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp477
import found.Pnp478
import found.Pnp329
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp362
import found.Pnp365
import found.Pnp368
import found.Pnp369
import found.Pnp373
import found.Pnp444
import found.Pnp446
import found.Pnp449
import found.Pnp451
import found.Pnp454
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp476

namespace Found.Pnp479

open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (ct)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_l mem_app_r)
open Found.Pnp365 (get)
open Found.Pnp368 (mem_map' eqL eqP eqL_refl eqP_refl)
open Found.Pnp369 (eqOB eqOB_refl)
open Found.Pnp373 (eqBB eqBB_refl)
open Found.Pnp444 (longT)
open Found.Pnp446 (regs)
open Found.Pnp449 (eqTR)
open Found.Pnp451 (InReg fp fp_full fp_agrees cons_updL long_fp mem_filtB_of mem_bindL_of)
open Found.Pnp454 (eqTR_eq)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM fill)
open Found.Pnp472 (grp grp_dist)
open Found.Pnp476 (bsOf cons_bsOf)
open Found.Pnp477 (InCh bsOf_mem mem_grp_of choice_unique)
open Found.Pnp478 (cntB sumL part_sum)

/-- The region of a, computed. -/
def pmOf (k : Nat) (a : Nat -> Bool) : List DNF -> (Nat -> Option Bool) -> List (Nat × Bool) × List Bool
  | [], _ => ([], [])
  | D :: Ds, rho =>
    match evalDNF a (longT k (ct D rho)) with
    | false => ((pmOf k a Ds rho).1, false :: (pmOf k a Ds rho).2)
    | true => (fp a (ct D rho) ++ (pmOf k a Ds (updL rho (fp a (ct D rho)))).1,
        true :: (pmOf k a Ds (updL rho (fp a (ct D rho)))).2)

theorem pmOf_in (k : Nat) (a : Nat -> Bool) : forall (Ds : List DNF) (rho : Nat -> Option Bool), Cons a rho ->
    pmOf k a Ds rho ∈ regs k Ds rho /\ InReg k a Ds rho (pmOf k a Ds rho)
  | [], _, _ => ⟨List.Mem.head _, rfl⟩
  | D :: Ds, rho, hc => by
    show (match evalDNF a (longT k (ct D rho)) with
      | false => ((pmOf k a Ds rho).1, false :: (pmOf k a Ds rho).2)
      | true => (fp a (ct D rho) ++ (pmOf k a Ds (updL rho (fp a (ct D rho)))).1,
          true :: (pmOf k a Ds (updL rho (fp a (ct D rho)))).2)) ∈ regs k (D :: Ds) rho /\
      InReg k a (D :: Ds) rho (match evalDNF a (longT k (ct D rho)) with
      | false => ((pmOf k a Ds rho).1, false :: (pmOf k a Ds rho).2)
      | true => (fp a (ct D rho) ++ (pmOf k a Ds (updL rho (fp a (ct D rho)))).1,
          true :: (pmOf k a Ds (updL rho (fp a (ct D rho)))).2))
    cases e : evalDNF a (longT k (ct D rho)) with
    | false =>
      obtain ⟨hm', hin'⟩ := pmOf_in k a Ds rho hc
      refine ⟨?_, Or.inl ⟨pmOf k a Ds rho, rfl, e, hin'⟩⟩
      exact mem_app_l _ _ (mem_map' (fun pm => (pm.1, false :: pm.2)) _ _ hm')
    | true =>
      have hq := mem_filtB_of (fun q => Nat.blt k q.length) _ _ (fp_full a (ct D rho)) (Nat.ble_eq_true_of_le (long_fp a k (ct D rho) e))
      obtain ⟨hm', hin'⟩ := pmOf_in k a Ds (updL rho (fp a (ct D rho)))
        (cons_updL a (fp a (ct D rho)) rho hc (fp_agrees a (ct D rho)))
      refine ⟨?_, Or.inr ⟨fp a (ct D rho), pmOf k a Ds (updL rho (fp a (ct D rho))), hq,
        fp_agrees a (ct D rho), rfl, hin'⟩⟩
      exact mem_app_r _ _ (mem_bindL_of
        (fun q => (regs k Ds (updL rho q)).map (fun pm : List (Nat × Bool) × List Bool => (q ++ pm.1, true :: pm.2)))
        (fp a (ct D rho)) _
        (mem_map' (fun pm : List (Nat × Bool) × List Bool => (fp a (ct D rho) ++ pm.1, true :: pm.2)) _ _ hm') _ hq)

/-- The choice of a for the star set u. -/
def chOf (k : Nat) (Ds : List DNF) (u : List Bool) (a : Nat -> Bool) : Choice :=
  ((fill u (bsOf u 0 a), (pmOf k a Ds (get (fill u (bsOf u 0 a)))).1),
    (pmOf k a Ds (get (fill u (bsOf u 0 a)))).2)

theorem chOf_mem (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) (a : Nat -> Bool) :
    chOf k Ds u a ∈ grp k Ds d u :=
  mem_grp_of k Ds d u _ (bsOf_mem l d u hu a) _ (pmOf_in k a Ds _ (cons_bsOf a u)).1

theorem chOf_in (k : Nat) (Ds : List DNF) (u : List Bool) (a : Nat -> Bool) : InCh k Ds a (chOf k Ds u a) :=
  ⟨cons_bsOf a u, (pmOf_in k a Ds _ (cons_bsOf a u)).2⟩

theorem chOf_eq (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) (a : Nat -> Bool)
    (x : Choice) (hx : x ∈ grp k Ds d u) (ix : InCh k Ds a x) : x = chOf k Ds u a :=
  choice_unique k Ds l d u hu a x _ hx (chOf_mem k Ds l d u hu a) ix (chOf_in k Ds u a)

theorem eqTR_refl (x : Choice) : eqTR x x = true :=
  eqP_refl _ _ (eqP_refl _ _ (eqL_refl eqOB eqOB_refl)
      (eqL_refl _ (eqP_refl _ _ (fun n => Found.Pnp115.beq_self n) eqBB_refl)))
    (eqL_refl eqBB eqBB_refl) x

/-- Counting by regions of the star set u. -/
theorem count_split (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d)
    (P : (Nat -> Bool) -> Bool) (A : List (Nat -> Bool)) :
    sumL (fun x => cntB (fun a => P a && eqTR x (chOf k Ds u a)) A) (grp k Ds d u) = cntB P A :=
  part_sum P (fun x a => eqTR x (chOf k Ds u a)) (grp k Ds d u) (grp_dist k Ds l d u hu) A
    (fun a _ _ => ⟨chOf k Ds u a, chOf_mem k Ds l d u hu a, eqTR_refl _⟩)
    (fun _ _ _ _ _ _ _ ex ey => (eqTR_eq _ _ ex).trans (eqTR_eq _ _ ey).symm)

end Found.Pnp479

#print axioms Found.Pnp479.pmOf_in
#print axioms Found.Pnp479.chOf_mem
#print axioms Found.Pnp479.chOf_in
#print axioms Found.Pnp479.chOf_eq
#print axioms Found.Pnp479.eqTR_refl
#print axioms Found.Pnp479.count_split
