/-
  T330 piece 2569. found/Pnp2569 -- AND is Hard6 in window 4's own form (hard6_andD).
  LibAccDep2Hard.Hard6 (copied from lib_shared/acc) with g = LibAccDagAnd.andB (front-peeled AND of Pnp2468 turned
  into window 4's back-peeled AND by LibAccAndFront.andR_eq and Pnp2553.andR_B), from Pnp2563.hard6_and. Also the
  local Hard6' of Pnp2563 is exactly LibAccDep2Hard.Hard6 (hard6_eq).
    * and_eqD, hard6_eq, hard6_congr, hard6_andD.
  CIC dependence: none.
-/
import found.Pnp2563
import found.Pnp2553
import lib.acc.AccDep2Hard
namespace Found.Pnp2569
set_option autoImplicit false

theorem and_eqD (k : Nat) (y : Nat -> Bool) : Found.Pnp2468.andB k y = LibAccDagAnd.andB y k := by
  rw [<- Found.Pnp2553.andR_B, LibAccAndFront.andR_eq]

theorem hard6_eq (g : (Nat -> Bool) -> Bool) (k s : Nat) :
    Found.Pnp2563.Hard6' g k s = LibAccDep2Hard.Hard6 g k s := rfl

theorem hard6_congr (g h : (Nat -> Bool) -> Bool) (k s : Nat) (e : forall y, g y = h y)
    (hg : LibAccDep2Hard.Hard6 g k s) : LibAccDep2Hard.Hard6 h k s :=
  fun A Out hinv hout => hg A Out hinv (fun y => (hout y).trans (e y).symm)

/-- **AND_k is Hard6 (window 4's form) for s forms when 10(s+1) <= k.** -/
theorem hard6_andD (k s : Nat) (h : 10 * (s + 1) ≤ k) : LibAccDep2Hard.Hard6 (fun y => LibAccDagAnd.andB y k) k s :=
  hard6_congr (Found.Pnp2468.andB k) _ k s (and_eqD k) (Found.Pnp2563.hard6_and k s h)

end Found.Pnp2569

#print axioms Found.Pnp2569.and_eqD
#print axioms Found.Pnp2569.hard6_eq
#print axioms Found.Pnp2569.hard6_congr
#print axioms Found.Pnp2569.hard6_andD
