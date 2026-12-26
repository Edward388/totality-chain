/-
  T330 piece 2721. found/Pnp2721 -- H67 path (i), piece K6f-16c1: the selection's final formulas read only its wires.
  To copy the chosen point (Pnp2720) the final bit formulas of the selection (Pnp2709.sel) must read only wires of the
  circuit built so far. Each selection step adds 1 + (M + 1) + k wires and its new formulas read wires of that step
  or are constants (cntW, bitW); so if the start formulas read wires below K, the final formulas read wires below
  K + |sel circuit| (sel_rb). Hence the round's bit formulas read only wires of the round circuit (roundB_rb).
    * len_sel, sel_rb, roundB_rb.
  CIC dependence: none.
-/
import found.Pnp2720
namespace Found.Pnp2721
set_option autoImplicit false
open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ)
open Found.Pnp2696 (V RB)
open Found.Pnp2709 (sel cntW bitW)

theorem len_sel {X : Type} (M k : Nat) (UY : X -> Nat -> V) (YB : X -> Nat -> Bool) :
    forall (ys : List X) (K : Nat) (ub pb : Nat -> V), (sel M k UY YB K ub pb ys).1.length = ys.length * (1 + (M + 1) + k)
  | [], _, _, _ => (Nat.zero_mul _).symm
  | y :: ys, K, ub, pb => by
    show (Found.Pnp2708.stepC K M k ub (UY y) pb (YB y) ++ (sel M k UY YB (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) ys).1).length = _
    rw [Found.Pnp2621.len_app', Found.Pnp2709.len_stepC, len_sel M k UY YB ys]
    show 1 + (M + 1) + k + ys.length * (1 + (M + 1) + k) = (ys.length + 1) * (1 + (M + 1) + k)
    generalize 1 + (M + 1) + k = Z
    lib_nat

/-- **The final formulas read only wires of the selection.** -/
theorem sel_rb {X : Type} (M k : Nat) (UY : X -> Nat -> V) (YB : X -> Nat -> Bool) :
    forall (ys : List X) (K : Nat) (ub pb : Nat -> V), (forall j, RB K (ub j)) -> (forall i, RB K (pb i)) ->
      (forall j, RB (K + (sel M k UY YB K ub pb ys).1.length) ((sel M k UY YB K ub pb ys).2.1 j)) /\
      (forall i, RB (K + (sel M k UY YB K ub pb ys).1.length) ((sel M k UY YB K ub pb ys).2.2 i))
  | [], K, ub, pb, hb, hp => ⟨hb, hp⟩
  | y :: ys, K, ub, pb, _, _ => by
    have hc : forall j, RB (K + 1 + (M + 1) + k) (cntW M K j) := by
      intro j
      unfold cntW
      cases e : Nat.blt j (M + 1) with
      | false => exact True.intro
      | true =>
        show K + 1 + j < K + 1 + (M + 1) + k
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true e) _) (Nat.le_add_right _ _)
    have hbw : forall i, RB (K + 1 + (M + 1) + k) (bitW M k K i) := by
      intro i
      unfold bitW
      cases e : Nat.blt i k with
      | false => exact True.intro
      | true =>
        show K + 1 + (M + 1) + i < K + 1 + (M + 1) + k
        exact Nat.add_lt_add_left (Nat.le_of_ble_eq_true e) _
    have ih := sel_rb M k UY YB ys (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) hc hbw
    have e : K + (sel M k UY YB K ub pb (y :: ys)).1.length =
        K + 1 + (M + 1) + k + (sel M k UY YB (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) ys).1.length := by
      rw [len_sel, len_sel]
      show K + (ys.length + 1) * (1 + (M + 1) + k) = K + 1 + (M + 1) + k + ys.length * (1 + (M + 1) + k)
      generalize ys.length = A
      lib_nat
    rw [e]
    exact ih

/-- **The round's bit formulas read only wires of the round circuit.** -/
theorem roundB_rb (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat)
    (W0 : List (List Nat)) (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat) (C : Circ) (y1 : List Bool)
    (ys : List (List Bool)) (i : Nat) :
    RB (Found.Pnp2718.roundC n L l f Cf k base W0 ps g hh M C y1 ys).length
      (Found.Pnp2718.roundB n L l f Cf k base W0 ps g hh M C y1 ys i) := by
  unfold Found.Pnp2718.roundC Found.Pnp2718.roundB
  rw [Found.Pnp2621.len_app']
  exact (sel_rb M k _ Found.Pnp2718.YBp _ _ _ (fun i => (FmV.cst (Found.Pnp2718.bitAt y1 i) : V))
    (Found.Pnp2718.uy_rb M _ _) (fun _ => True.intro)).2 i

end Found.Pnp2721

#print axioms Found.Pnp2721.len_sel
#print axioms Found.Pnp2721.sel_rb
#print axioms Found.Pnp2721.roundB_rb
