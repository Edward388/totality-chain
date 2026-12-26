/-
  T330 piece 2854. found/Pnp2854 -- W53s attack (X3), step X3-1: mask parity fixes the mod 2 residue of a gate.
  For a gate with coefficients a, its mod 2 mask is mk a i = odd (a i). The parity of the linear form a . x equals the
  parity of a . 1 flipped by the parity of the number of zeros of x inside the mask (lin_par). So on the inputs where
  every gate mask has an even number of zeros (the filter set of Pnp2852 with the gate masks gm gs), every gate keeps
  its all-ones residue mod 2 (gate_par). On that set each gate is a function of its mod 3 residue only.
    * odd, odd_add, odd_cond, mk, lin_par, lin_even, gm, mem_gm, gate_par.
  CIC dependence: none.
-/
import found.Pnp2852
namespace Found.Pnp2854
set_option autoImplicit false
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2852 (zpm allZ allZ_mem)

def odd : Nat -> Bool
  | 0 => false
  | n + 1 => !odd n

theorem odd_add (a : Nat) : forall b, odd (a + b) = xor (odd a) (odd b)
  | 0 => by show odd a = xor (odd a) false; cases odd a <;> rfl
  | b + 1 => by
    show (!odd (a + b)) = xor (odd a) (!odd b)
    rw [odd_add a b]
    cases odd a <;> cases odd b <;> rfl

theorem odd_cond (c : Bool) (v : Nat) : odd (cond c v 0) = (c && odd v) := by
  cases c <;> rfl

def mk (a : Nat -> Nat) : Nat -> Bool := fun i => odd (a i)

/-- **The parity of a . x is that of a . 1, flipped by the zeros of x inside the mask.** -/
theorem lin_par (a : Nat -> Nat) (x : Nat -> Bool) : forall m,
    odd (lsum a x m) = xor (odd (lsum a (fun _ => true) m)) (!zpm (mk a) x m)
  | 0 => rfl
  | m + 1 => by
    show odd (lsum a x m + cond (x m) (a m) 0) =
      xor (odd (lsum a (fun _ => true) m + cond true (a m) 0)) (!cond (odd (a m)) (cond (x m) (zpm (mk a) x m) (!zpm (mk a) x m)) (zpm (mk a) x m))
    rw [odd_add, odd_add, odd_cond, odd_cond, lin_par a x m]
    generalize odd (lsum a (fun _ => true) m) = B
    generalize zpm (mk a) x m = Z
    generalize odd (a m) = u
    generalize x m = c
    cases B <;> cases Z <;> cases u <;> cases c <;> rfl

theorem lin_even (a : Nat -> Nat) (x : Nat -> Bool) (m : Nat) (h : zpm (mk a) x m = true) :
    odd (lsum a x m) = odd (lsum a (fun _ => true) m) := by
  rw [lin_par, h]
  cases odd (lsum a (fun _ => true) m) <;> rfl

/-- The mod 2 masks of a gate list. -/
def gm : List Gate -> List (Nat -> Bool)
  | [] => []
  | g :: gs => mk g.1 :: gm gs

theorem mem_gm : forall (gs : List Gate) (g : Gate), List.Mem g gs -> List.Mem (mk g.1) (gm gs)
  | [], _, h => nomatch h
  | g :: gs, g', h => by
    cases h with
    | head => exact .head _
    | tail _ h' => exact .tail _ (mem_gm gs g' h')

/-- **On the filter set of the gate masks every gate keeps its all-ones residue mod 2.** -/
theorem gate_par (m : Nat) (gs : List Gate) (x : Nat -> Bool) (h : allZ m x (gm gs) = true) :
    forall g, List.Mem g gs -> odd (lsum g.1 x m) = odd (lsum g.1 (fun _ => true) m) :=
  fun g hg => lin_even g.1 x m (allZ_mem m x (gm gs) h (mk g.1) (mem_gm gs g hg))

end Found.Pnp2854

#print axioms Found.Pnp2854.odd_add
#print axioms Found.Pnp2854.odd_cond
#print axioms Found.Pnp2854.lin_par
#print axioms Found.Pnp2854.lin_even
#print axioms Found.Pnp2854.mem_gm
#print axioms Found.Pnp2854.gate_par
