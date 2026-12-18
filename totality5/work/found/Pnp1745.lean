/-
  T330 piece 1745. found/Pnp1745 -- the closing of one item check (route (a)-2, PNP_MAP note 91
  progress 394, completeness step H6z-4a): (1) the item configuration the checker rebuilds, cI wc
  (Pnp1528), always reads like the item it was built from (GoodItem, Pnp1438): its pc is the pc field
  of the item and its registers below T are the decoded register fields (good_cI). (2) The decision
  form of the joined cell check (chk_cellD, Pnp1735) says: the goal cell holds, or a run reaches the
  rejecting exit, or a run reaches a c1 failure exit with a true reason. When the checker's run from
  the same start reaches an exit E other than the rejecting one, runs being deterministic (iruns_det,
  Pnp1631) rule out the second case, and false reasons rule out the third (cell_close).

  good_cI, cell_close.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1735
import found.Pnp1631

namespace Found.Pnp1745

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (GoodItem)
open Found.Pnp1528 (cI)

theorem good_cI (wc : Cfg) (xs : List (List Bool)) (k Q W T : Nat) (C0 C1 Ps : Nat -> List Bool) :
    GoodItem xs k W T C0 C1 Ps (cI wc xs k Q W T C0 C1 Ps) Q := by
  refine ⟨fun r hr => ?_, rfl⟩
  show (bif Nat.blt r T then Found.Pnp1430.decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0)
    else wc.regs r) = _
  have hb : Nat.blt r T = true := Nat.ble_eq_true_of_le hr
  rw [hb]
  rfl

theorem cell_close (xs : List (List Bool)) (q : List IIns) (o0 E Nr0 Nn Nn2 Nn_2 Qf n : Nat) (x ya : Nat -> List Bool)
    (Goal V : Prop) (CW : List Bool -> Nat -> Prop)
    (D : Goal \/ (Exists fun Nr => Exists fun y => IRuns xs q Nr o0 x Nn_2 y) \/
      (Exists fun Nr => Exists fun y => (IRuns xs q Nr o0 x Nn y /\ V) \/
        (IRuns xs q Nr o0 x Nn2 y /\ Exists fun qs => binV qs = Qf /\ Exists fun i => i < n /\ CW qs i)))
    (hrun : IRuns xs q Nr0 o0 x E ya) (hE : q.length <= E) (hN : q.length <= Nn_2) (hne : Not (E = Nn_2))
    (hV : Not V) (hC : forall qs : List Bool, binV qs = Qf -> forall i, i < n -> Not (CW qs i)) : Goal := by
  cases D with
  | inl g => exact g
  | inr D =>
    cases D with
    | inl r =>
      obtain ⟨Nr, y, hy⟩ := r
      exact absurd (Found.Pnp1631.iruns_det xs q Nr0 Nr o0 E Nn_2 x ya y hrun hy hE hN).1 hne
    | inr r =>
      obtain ⟨_, _, hy⟩ := r
      cases hy with
      | inl a => exact absurd a.2 hV
      | inr a =>
        obtain ⟨qs, hq, i, hi, hc⟩ := a.2
        exact absurd hc (hC qs hq i hi)

end Found.Pnp1745

#print axioms Found.Pnp1745.good_cI
#print axioms Found.Pnp1745.cell_close
