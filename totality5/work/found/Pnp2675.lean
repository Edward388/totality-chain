/-
  T330 piece 2675. found/Pnp2675 -- W53s attack (s7), step s7a: the depth-2 MOD_6 circuits of W53 are functions of
  their t linear forms mod 6, so the linear bound of Pnp2560 applies to them directly.
  A period-6 gate only sees its linear form mod 6 (Pnp2661.per_md), so the top value md 6 (c + cnt) is a fixed
  function cntV of the list of form values mod 6 (cnt_vals). The two AND functions of the chain agree (andB_eq).
  Hence a depth-2 circuit with t period-6 gates and top MOD_6 accepting {0} that computes AND_n has n < 10(t+1)
  (w53_linear, from Pnp2560.and_linear): the isolation form of attack (s7), stated in the W53 gate model. The
  superpolynomial target W53s needs the top's symmetric-sum structure beyond this.
    * lsum_sw, cntV, cnt_vals, andx_shift, andB_eq, w53_linear.
  CIC dependence: none.
-/
import found.Pnp2674
import found.Pnp2560
namespace Found.Pnp2675
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2672 (band_assoc)

theorem lsum_sw (a : Nat -> Nat) (x : Nat -> Bool) : forall n, lsum a x n = LibAccMod2Affine.sw a x n
  | 0 => rfl
  | n + 1 => by
    show lsum a x n + cond (x n) (a n) 0 = LibAccMod2Affine.sw a x n + cond (x n) (a n) 0
    rw [lsum_sw a x n]

/-- The number of gates on, from the list of form values. -/
def cntV : List Gate -> List Nat -> Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | g :: gs, v :: vs => cond (g.2 v) 1 0 + cntV gs vs

theorem cnt_vals (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) ->
    cntV gs ((gs.map (fun g => g.1)).map (fun a => md 6 (LibAccMod2Affine.sw a x n))) = Found.Pnp2589.cnt n x gs
  | [], _ => rfl
  | g :: gs, hp => by
    show cond (g.2 (md 6 (LibAccMod2Affine.sw g.1 x n))) 1 0 + cntV gs _ = cond (g.2 (lsum g.1 x n)) 1 0 + Found.Pnp2589.cnt n x gs
    rw [cnt_vals n x gs (fun g' h => hp g' (.tail _ h)), lsum_sw, <- Found.Pnp2661.per_md 6 g.2 (hp g (.head _))]

theorem andx_shift (x : Nat -> Bool) : forall n, (x 0 && LibAccDagAnd.andB (Found.Pnp2468.shx x) n) = LibAccDagAnd.andB x (n + 1)
  | 0 => by show (x 0 && true) = (true && x 0); cases x 0 <;> rfl
  | n + 1 => by
    show (x 0 && (LibAccDagAnd.andB (Found.Pnp2468.shx x) n && x (n + 1))) = (LibAccDagAnd.andB x (n + 1) && x (n + 1))
    rw [<- band_assoc, andx_shift x n]

theorem andB_eq : forall (n : Nat) (x : Nat -> Bool), Found.Pnp2468.andB n x = LibAccDagAnd.andB x n
  | 0, _ => rfl
  | n + 1, x => by
    show (x 0 && Found.Pnp2468.andB n (Found.Pnp2468.shx x)) = _
    rw [andB_eq n, andx_shift]

/-- **The linear bound for the W53 gate model.** -/
theorem w53_linear (n c : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt n x gs)) 0 = LibAccDagAnd.andB x n) :
    n < 10 * (gs.length + 1) := by
  have h := Found.Pnp2560.and_linear n (gs.map (fun g => g.1)) (fun vs => Nat.beq (md 6 (c + cntV gs vs)) 0)
    (fun x => by rw [cnt_vals n x gs hp, hC x, andB_eq])
  rw [Found.Pnp2665.len_map'] at h
  exact h

end Found.Pnp2675

#print axioms Found.Pnp2675.lsum_sw
#print axioms Found.Pnp2675.cnt_vals
#print axioms Found.Pnp2675.andx_shift
#print axioms Found.Pnp2675.andB_eq
#print axioms Found.Pnp2675.w53_linear
