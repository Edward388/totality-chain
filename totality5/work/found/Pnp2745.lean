/-
  T330 piece 2745. found/Pnp2745 -- H67 path (i), piece K6f-20g1: the size of one value-wire threshold gadget.
  The value-wire question formulas (Pnp2736.qEV) are wires and constants only (Pnp2735.Z_QV), so they cost exactly
  their length (size_qEV). A value-wire threshold gadget with point records W (at most Wb, points of length n + 1),
  seeds g m (at most Tb, each of length m (l L + 1) + m), question length at most QB and counter circuits of size at
  most SC adds at most GV = Tb (QB + 1 + SC) + (Tb + 1) 3 (hh + 1) gates (thr_GV). The term Wb 3 2^(n+1) of the
  point-formula gadget (Pnp2725.thr_G) is gone: no table multiplexer is built per question.
    * size_qEV, thr_GV.
  CIC dependence: none.
-/
import found.Pnp2743
namespace Found.Pnp2745
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2706 (sumN)

theorem size_qEV (l L n m : Nat) (W : List (Prod (List Nat) Nat)) (z : List Bool) :
    sizeC (Found.Pnp2736.qEV l L n m W z) = (Found.Pnp2736.qEV l L n m W z).length := by
  rw [Found.Pnp2699.size_gS]
  unfold Found.Pnp2736.qEV
  rw [Found.Pnp2700.gS_hInF, Found.Pnp2735.gS_Z _ (Found.Pnp2735.Z_QV W), Nat.zero_add]

/-- **One value-wire gadget's size increase.** -/
theorem thr_GV (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (W : List (Prod (List Nat) Nat))
    (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh m : Nat) (C1 : Circ)
    (Wb Tb QB SC : Nat) (hW : forall p, List.Mem p W -> p.1.length = n + 1) (hWb : W.length ≤ Wb)
    (hT : forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) (hTb : (g m).length ≤ Tb)
    (hQB : forall w, w ≤ Wb -> Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤ QB)
    (hSC : sizeC (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 ≤ SC) :
    sizeC (Found.Pnp2737.thrC n L l f Cf W ps y g hh m C1) ≤
      sizeC C1 + (Tb * (QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) := by
  unfold Found.Pnp2737.thrC Found.Pnp2737.chR
  rw [Found.Pnp2693.size_app]
  have h1 := Found.Pnp2706.chain_sizeS (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1
    (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 (Found.Pnp2736.qEV l L n m W) (g m) C1
  have h2 : sumN (fun z => sizeC (Found.Pnp2736.qEV l L n m W z) + 1 + sizeC (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1) (g m)
      ≤ (g m).length * (QB + 1 + SC) := by
    apply Found.Pnp2725.sumN_le
    intro z hz
    rw [size_qEV, Found.Pnp2736.len_qEV l L n m W hW z (hT z hz)]
    exact Nat.add_le_add (Nat.add_le_add_right (hQB W.length hWb) 1) hSC
  have h3 := Nat.mul_le_mul_right (QB + 1 + SC) hTb
  have h4 := Found.Pnp2702.size_rows (Found.Pnp2703.chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1
    (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 (Found.Pnp2736.qEV l L n m W) C1 (g m)).1.length (hh + 1)
    (Found.Pnp2705.ansF (Found.Pnp2703.chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 (Found.Pnp2736.qEV l L n m W) C1 (g m)).2)
    (Found.Pnp2705.gates_ansF _) (g m).length
  have h5 := Nat.mul_le_mul_right (3 * (hh + 1)) (Nat.succ_le_succ hTb)
  rw [Nat.add_assoc] at *
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans h1 (Nat.add_le_add_left (Nat.le_trans h2 h3) _)) (Nat.le_trans h4 h5))
    (Nat.le_of_eq (Nat.add_assoc _ _ _))

end Found.Pnp2745

#print axioms Found.Pnp2745.size_qEV
#print axioms Found.Pnp2745.thr_GV
