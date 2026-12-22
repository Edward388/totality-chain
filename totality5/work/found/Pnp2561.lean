/-
  T330 piece 2561. found/Pnp2561 -- the linear bound of Pnp2560 is tight up to the constant.
  With the n unit forms x_0, ..., x_{n-1} (units n) and the output function "every value is 1" (allOne), a function
  of n MOD_6 linear forms computes AND_n (and_units). So with an arbitrary output function the number of forms needed
  for AND_n is between n/10 - 1 (Pnp2560.and_linear) and n: a stronger (super-linear) bound needs a restricted top
  function, such as a MOD_6 gate over Boolean bottom gates (the W53 model).
    * shf, sw_head, sw_zero, sw_shf, units, allOne, map_shf, md_cond, and_units.
  CIC dependence: none.
-/
import found.Pnp2560
namespace Found.Pnp2561
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open Found.Pnp2468 (andB shx)

/-- Shift a form one input to the right (coefficient 0 on x_0). -/
def shf (a : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => a j

theorem idH (p q r : Nat) : p + q + r = r + (p + q) := by lib_nat

/-- Peel off input 0. -/
theorem sw_head (a : Nat -> Nat) (x : Nat -> Bool) : forall n : Nat,
    sw a x (n + 1) = cond (x 0) (a 0) 0 + sw (fun j => a (j + 1)) (shx x) n
  | 0 => by show 0 + cond (x 0) (a 0) 0 = cond (x 0) (a 0) 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show sw a x (n + 1) + cond (x (n + 1)) (a (n + 1)) 0 =
      cond (x 0) (a 0) 0 + (sw (fun j => a (j + 1)) (shx x) n + cond (x (n + 1)) (a (n + 1)) 0)
    rw [sw_head a x n, Nat.add_assoc]

theorem sw_zero (x : Nat -> Bool) : forall n : Nat, sw (fun _ => 0) x n = 0
  | 0 => rfl
  | n + 1 => by
    show sw (fun _ => 0) x n + cond (x n) 0 0 = 0
    rw [sw_zero x n]; cases x n <;> rfl

theorem sw_shf (a : Nat -> Nat) (x : Nat -> Bool) (n : Nat) : sw (shf a) x (n + 1) = sw a (shx x) n := by
  rw [sw_head]
  show cond (x 0) 0 0 + sw a (shx x) n = sw a (shx x) n
  cases x 0 <;> exact Nat.zero_add _

def u0 (j : Nat) : Nat := cond (Nat.beq j 0) 1 0

/-- The n unit forms x_0, ..., x_{n-1}. -/
def units : Nat -> List (Nat -> Nat)
  | 0 => []
  | n + 1 => u0 :: (units n).map shf

def allOne : List Nat -> Bool
  | [] => true
  | v :: l => Nat.beq v 1 && allOne l

theorem map_shf (x : Nat -> Bool) (n : Nat) : forall L : List (Nat -> Nat),
    (L.map shf).map (fun a => md 6 (sw a x (n + 1))) = L.map (fun a => md 6 (sw a (shx x) n))
  | [] => rfl
  | a :: L => by
    show md 6 (sw (shf a) x (n + 1)) :: (L.map shf).map (fun a => md 6 (sw a x (n + 1))) =
      md 6 (sw a (shx x) n) :: L.map (fun a => md 6 (sw a (shx x) n))
    rw [sw_shf, map_shf x n L]

theorem sw_u0 (x : Nat -> Bool) (n : Nat) : sw u0 x (n + 1) = cond (x 0) 1 0 := by
  rw [sw_head]
  have e : sw (fun j => u0 (j + 1)) (shx x) n = sw (fun _ => 0) (shx x) n := rfl
  rw [e, sw_zero, Nat.add_zero]
  rfl

/-- **Tightness**: n MOD_6 linear forms and the output "all values are 1" compute AND_n. -/
theorem and_units : forall (n : Nat) (x : Nat -> Bool), allOne ((units n).map (fun a => md 6 (sw a x n))) = andB n x
  | 0, _ => rfl
  | n + 1, x => by
    show (Nat.beq (md 6 (sw u0 x (n + 1))) 1 && allOne (((units n).map shf).map (fun a => md 6 (sw a x (n + 1))))) =
      (x 0 && andB n (shx x))
    rw [map_shf, and_units n (shx x), sw_u0]
    cases x 0 <;> rfl

theorem len_units : forall n : Nat, (units n).length = n
  | 0 => rfl
  | n + 1 => by
    show ((units n).map shf).length + 1 = n + 1
    rw [Found.Pnp2554.len_map', len_units n]

end Found.Pnp2561

#print axioms Found.Pnp2561.idH
#print axioms Found.Pnp2561.sw_head
#print axioms Found.Pnp2561.sw_zero
#print axioms Found.Pnp2561.sw_shf
#print axioms Found.Pnp2561.map_shf
#print axioms Found.Pnp2561.sw_u0
#print axioms Found.Pnp2561.and_units
#print axioms Found.Pnp2561.len_units
