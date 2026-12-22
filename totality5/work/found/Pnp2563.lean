/-
  T330 piece 2563. found/Pnp2563 -- AND_k is hard for s MOD_6 forms in window 4's Hard6 sense (hard6_and).
  Hard6' g k s (the same statement as LibAccDep2Hard.Hard6 of window 4, written here until that module reaches
  lib_shared): no output Out that is determined by the values mod 6 of s linear forms equals g. For g = AND_k and
  10(s+1) <= k this holds: the points "all true" and "the complement of a zero-sum set" agree on every form, so the
  columns of the forms are zero-sum free (Pnp2560 argument with an arbitrary Out), and Pnp2559.zsf_bound bounds them.
    * Hard6', ss_A, cols_zsfH, hard6_and.
  CIC dependence: none.
-/
import found.Pnp2560
namespace Found.Pnp2563
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open Found.Pnp2468 (andB)
open Found.Pnp2558 (ZSF ss)
open Found.Pnp2560 (ssA sw_off zz_one md_off and_true' and_false')

def Hard6' (g : (Nat -> Bool) -> Bool) (k s : Nat) : Prop :=
  forall (A : Nat -> Nat -> Nat) (Out : (Nat -> Bool) -> Bool),
    (forall x y, (forall i, i < s -> md 6 (sw (A i) x k) = md 6 (sw (A i) y k)) -> Out x = Out y) ->
    (forall y, Out y = g y) -> False

theorem ss_A (A : Nat -> Nat -> Nat) (s : Nat -> Bool) (i : Nat) : forall n : Nat,
    ss (fun j i => A i j) s n i = ssA (A i) s n
  | 0 => rfl
  | n + 1 => by
    show ss (fun j i => A i j) s n i + cond (s n) (A i n) 0 = ssA (A i) s n + cond (s n) (A i n) 0
    rw [ss_A A s i n]

theorem cols_zsfH (k s : Nat) (A : Nat -> Nat -> Nat) (Out : (Nat -> Bool) -> Bool)
    (hinv : forall x y, (forall i, i < s -> md 6 (sw (A i) x k) = md 6 (sw (A i) y k)) -> Out x = Out y)
    (hout : forall y, Out y = andB k y) : ZSF (s + 1) (fun j i => A i j) k := by
  intro t ht j hj
  cases htj : t j with
  | false => rfl
  | true =>
    exfalso
    have hm : forall i, i < s -> md 6 (sw (A i) (fun _ => true) k) = md 6 (sw (A i) (fun q => !(t q)) k) :=
      fun i hi => by
        rw [sw_off (A i) t k]
        apply md_off
        rw [<- ss_A A t i k]
        exact zz_one (s + 1) _ ht i (Nat.lt_succ_of_lt hi)
    have e := hinv (fun _ => true) (fun q => !(t q)) hm
    rw [hout, hout, and_true',
      and_false' k (fun q => !(t q)) j hj (by show (!(t j)) = false; rw [htj]; rfl)] at e
    exact Bool.noConfusion e

/-- **AND_k is Hard6 for s forms once 10(s+1) <= k.** -/
theorem hard6_and (k s : Nat) (h : 10 * (s + 1) ≤ k) : Hard6' (andB k) k s := fun A Out hinv hout =>
  Nat.not_succ_le_self _ (Nat.le_trans
    (Found.Pnp2559.zsf_bound s (fun j i => A i j) k (cols_zsfH k s A Out hinv hout)) h)

end Found.Pnp2563

#print axioms Found.Pnp2563.ss_A
#print axioms Found.Pnp2563.cols_zsfH
#print axioms Found.Pnp2563.hard6_and
