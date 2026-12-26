/-
  T330 piece 2838. found/Pnp2838 -- H67 path (i), piece K6f-23f6e3: the size of the fill outputs.
  The point scan scanG (Pnp2775) records one answer wire per point (len_scanG). The fill output formulas firstF have one
  gate per bit per point and k formulas when the points have length k (Pnp2773.gS_firstF), and the value formula over
  the answer wires has 3 gates per point (Pnp2801.gates_selF). So the fill outputs of full_size (Pnp2833) cost exactly
  |pts| k + k + 3 |pts| + 1 (fill_out_size), with totL pts = |pts| k (totL_eq).
    * len_scanG, totL_eq, fill_out_size.
  CIC dependence: none.
-/
import found.Pnp2837
namespace Found.Pnp2838
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)

theorem len_scanG (F : List Bool -> V) (ws : List Nat) (Ch : Circ) (o : Nat) : forall (pts : List (List Bool)) (C1 : Circ),
    (Found.Pnp2775.scanG F ws Ch o pts C1).2.length = pts.length
  | [], _ => rfl
  | y :: ys, C1 => by
    show ((Found.Pnp2775.scanG F ws Ch o ys _).2).length + 1 = ys.length + 1
    rw [len_scanG F ws Ch o ys]

theorem totL_eq (k : Nat) : forall pts : List (List Bool), (forall y, List.Mem y pts -> y.length = k) ->
    Found.Pnp2773.totL pts = pts.length * k
  | [], _ => (Nat.zero_mul k).symm
  | y :: ys, h => by
    show y.length + Found.Pnp2773.totL ys = (ys.length + 1) * k
    rw [h y (.head _), totL_eq k ys (fun z hz => h z (.tail _ hz)), Nat.succ_mul, Nat.add_comm]

/-- **The fill outputs cost |pts| k + k + 3 |pts| + 1.** -/
theorem fill_out_size (n L base : Nat) (C0 : Circ) (EQ : List V) (pts : List (List Bool)) (d : List Bool) (k : Nat)
    (hd : d.length = k) (hk : forall y, List.Mem y pts -> y.length = k) (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    sizeC ((Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2 ++ [Found.Pnp2787.fillHV n L base C0 EQ pts d Ch o Ce oe]) =
      (pts.length * k + k) + (3 * pts.length + 1) := by
  rw [Found.Pnp2609.sizeC_app, Found.Pnp2801.size_list]
  have hw := len_scanG (Found.Pnp2781.tbF base) (Found.Pnp2765.srC n L EQ Ch o L [] C0).2 Ce oe pts (Found.Pnp2765.srC n L EQ Ch o L [] C0).1
  have hF := Found.Pnp2773.gS_firstF k d hd _ pts hw hk
  show Found.Pnp2699.gS (Found.Pnp2768.firstF d (Found.Pnp2764.rdF _) pts) + (Found.Pnp2768.firstF d (Found.Pnp2764.rdF _) pts).length +
    (Found.Pnp314.gatesV (Found.Pnp2787.fillHV n L base C0 EQ pts d Ch o Ce oe) + 1 + 0) = _
  rw [hF.1, hF.2, totL_eq k pts hk]
  unfold Found.Pnp2787.fillHV
  rw [Found.Pnp2801.gates_selF base d _ pts hw]

end Found.Pnp2838

#print axioms Found.Pnp2838.len_scanG
#print axioms Found.Pnp2838.totL_eq
#print axioms Found.Pnp2838.fill_out_size
