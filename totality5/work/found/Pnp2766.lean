/-
  T330 piece 2766. found/Pnp2766 -- H67 path (i), piece K6f-21d8: the size of the search circuit.
  Each search step of Pnp2764 adds the question wires (pLen n L |EQ| of them, no gates), one false wire, a copy of the
  PrefL circuit Ch and one negation wire (size 1; negation costs no gate). So m steps of srC add exactly m (pLen n L |EQ| + 1 + sizeC Ch + 1)
  to the size (srC_size), when the context formulas EQ have no gates. With Ch of size pe e (pLen n L qd) from
  Pnp2763.circ_pref, the search costs L times a polynomial in pLen.
    * Z_rdF, Z_pInF, size_step, ar_s, srC_size.
  CIC dependence: none.
-/
import found.Pnp2765
namespace Found.Pnp2766
set_option autoImplicit false
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V Z)
open Found.Pnp2697 (qGad)
open Found.Pnp2764 (rdF pInF stepC)
open Found.Pnp2765 (srC)

theorem Z_rdF : forall ws : List Nat, Z (rdF ws)
  | [] => fun _ h => nomatch h
  | w :: ws => fun f hf => by
    cases hf with
    | head => rfl
    | tail _ h => exact Z_rdF ws f h

theorem Z_pInF (n L m : Nat) (EQ : List V) (ws : List Nat) (hEQ : Z EQ) : Z (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) := by
  unfold pInF
  apply Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_trF m)
  apply Found.Pnp2696.Z_encF
  · exact Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_trF (n + 1)) (Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_trF L) hEQ)
  · apply Found.Pnp2696.Z_encF _ _ (Found.Pnp2696.Z_app _ _ (Z_rdF ws) (fun f hf => by
      cases hf with
      | head => rfl
      | tail _ h => exact nomatch h))
    exact fun _ h => nomatch h

theorem size_step (n L m : Nat) (EQ : List V) (ws : List Nat) (C1 Ch : Circ) (o : Nat) (hEQ : Z EQ)
    (hL : ws.length + 1 + m = L) :
    sizeC (stepC n L m EQ ws C1 Ch o) = sizeC C1 + (Found.Pnp2763.pLen n L EQ.length + 1) + sizeC Ch + 1 := by
  unfold stepC
  rw [Found.Pnp2693.size_app, Found.Pnp2697.qGad_size C1 _ Ch (Z_pInF n L m EQ ws hEQ),
    Found.Pnp2764.len_pInF n L EQ _ m (by rw [Found.Pnp2621.len_app', Found.Pnp2765.len_rdF]; exact hL)]
  rfl

theorem ar_s (a S m : Nat) : a + S + m * S = a + (m + 1) * S := by lib_nat

/-- **The size of the search circuit.** -/
theorem srC_size (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat) (hEQ : Z EQ) :
    forall (m : Nat) (ws : List Nat) (C1 : Circ), ws.length + m = L ->
    sizeC (srC n L EQ Ch o m ws C1).1 = sizeC C1 + m * (Found.Pnp2763.pLen n L EQ.length + 1 + sizeC Ch + 1)
  | 0, _, C1, _ => (Nat.add_zero (sizeC C1)).symm.trans (congrArg (sizeC C1 + ·) (Nat.zero_mul _).symm)
  | m + 1, ws, C1, hL => by
    have hL' : ws.length + 1 + m = L := by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hL
    show sizeC (srC n L EQ Ch o m _ (stepC n L m EQ ws C1 Ch o)).1 = _
    rw [srC_size n L EQ Ch o hEQ m _ _ (by rw [Found.Pnp2621.len_app']; exact hL'), size_step n L m EQ ws C1 Ch o hEQ hL']
    have e : sizeC C1 + (Found.Pnp2763.pLen n L EQ.length + 1) + sizeC Ch + 1 =
        sizeC C1 + (Found.Pnp2763.pLen n L EQ.length + 1 + sizeC Ch + 1) := by
      generalize Found.Pnp2763.pLen n L EQ.length = p
      generalize sizeC Ch = c
      generalize sizeC C1 = a
      lib_nat
    rw [e, ar_s]

end Found.Pnp2766

#print axioms Found.Pnp2766.Z_rdF
#print axioms Found.Pnp2766.Z_pInF
#print axioms Found.Pnp2766.size_step
#print axioms Found.Pnp2766.ar_s
#print axioms Found.Pnp2766.srC_size
