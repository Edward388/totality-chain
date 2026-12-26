/-
  T330 piece 2773. found/Pnp2773 -- H67 path (i), piece K6f-21e5: the size of the fill circuit.
  A point test of Pnp2767 with a constant comparison bit costs the question wires, one false wire, the evaluator
  circuit Ce and a 4-gate xor wire (ptGad_size). The scan of Pnp2769 adds these over the points (scan_size), and the
  fill circuit fillC of Pnp2771 costs the search of Pnp2766 plus the scan (fill_size). The output formulas firstF
  have exactly one gate per bit per point (gS_firstF), so they add |pts| k gates when all points have length k.
    * Z_ptE, ptGad_size, scS, ar4, ar5, scan_size, fill_size, gS_cons, gS_muxF, len_muxF, totL, gS_cstF0, gS_firstF.
  CIC dependence: none.
-/
import found.Pnp2771
import found.Pnp2772
namespace Found.Pnp2773
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V Z)
open Found.Pnp2697 (qGad)
open Found.Pnp2699 (gS)
open Found.Pnp2700 (cstF)
open Found.Pnp2764 (rdF)
open Found.Pnp2765 (srC)
open Found.Pnp2767 (ptE ptGad xorF)
open Found.Pnp2769 (scanC)

theorem Z_ptE (y : List Bool) (ws : List Nat) : Z (ptE y ws) :=
  Found.Pnp2696.Z_encF _ _ (Found.Pnp2767.Z_cstF y) (Found.Pnp2766.Z_rdF ws)

/-- **The size of one point test.** -/
theorem ptGad_size (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (c : Bool) :
    sizeC (ptGad C1 y ws Ch o (FmV.cst c)) = sizeC C1 + ((ptE y ws).length + 1) + sizeC Ch + 4 := by
  unfold ptGad
  rw [Found.Pnp2693.size_app, Found.Pnp2697.qGad_size C1 _ Ch (Z_ptE y ws)]
  rfl

/-- The cost of the scan over the points. -/
def scS (ws : List Nat) (Ce : Circ) : List (List Bool) -> Nat
  | [] => 0
  | y :: ys => (ptE y ws).length + 1 + sizeC Ce + 4 + scS ws Ce ys

theorem ar4 (a b c : Nat) : a + b + c + 4 + 0 = a + (b + c + 4) := by lib_nat

theorem ar5 (a b c S : Nat) : a + b + c + 4 + S = a + (b + c + 4 + S) := by lib_nat

/-- **The size of the scan.** -/
theorem scan_size (f : List Bool -> Bool) (ws : List Nat) (Ce : Circ) (oe : Nat) : forall (pts : List (List Bool)) (C1 : Circ),
    sizeC (scanC f ws Ce oe pts C1).1 = sizeC C1 + scS ws Ce pts
  | [], C1 => rfl
  | y :: ys, C1 => by
    show sizeC (scanC f ws Ce oe ys (ptGad C1 y ws Ce oe (FmV.cst (f y)))).1 = sizeC C1 + ((ptE y ws).length + 1 + sizeC Ce + 4 + scS ws Ce ys)
    rw [scan_size f ws Ce oe ys, ptGad_size]
    generalize (ptE y ws).length = p
    generalize sizeC Ce = e
    generalize sizeC C1 = a
    generalize scS ws Ce ys = s
    lib_nat

/-- **The size of the fill circuit.** -/
theorem fill_size (n L : Nat) (f : List Bool -> Bool) (ps pts : List (List Bool)) (d : List Bool) (Ch : Circ) (o : Nat)
    (Ce : Circ) (oe : Nat) :
    sizeC (Found.Pnp2771.fillC n L f ps pts d Ch o Ce oe).1 =
      L * (Found.Pnp2763.pLen n L (Found.Pnp2762.Qps f ps).length + 1 + sizeC Ch + 1) +
        scS (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2 Ce pts := by
  show sizeC (scanC f (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2 Ce oe pts
    (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).1).1 = _
  rw [scan_size, Found.Pnp2766.srC_size n L _ Ch o (Found.Pnp2767.Z_cstF _) L [] [] (Nat.zero_add L),
    Found.Pnp2771.len_cstF]
  exact congrArg (· + _) (Nat.zero_add _)

theorem gS_cons (f : V) (l : List V) : gS (f :: l) = gatesV f + gS l := rfl

/-- **The multiplexer adds one gate per bit.** -/
theorem gS_muxF (D : V) (hD : gatesV D = 0) : forall (y : List Bool) (r : List V), y.length = r.length ->
    gS (Found.Pnp2768.muxF D y r) = gS r + y.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | c :: y, r0 :: r, h => by
    have ih := gS_muxF D hD y r (Nat.succ.inj h)
    show gatesV (cond c (FmV.or D r0) (FmV.and (FmV.neg D) r0)) + gS (Found.Pnp2768.muxF D y r) = gatesV r0 + gS r + (y.length + 1)
    have hg : gatesV (cond c (FmV.or D r0) (FmV.and (FmV.neg D) r0)) = gatesV r0 + 1 := by
      cases c with
      | true => show gatesV D + gatesV r0 + 1 = _; rw [hD, Nat.zero_add]
      | false => show gatesV D + gatesV r0 + 1 = _; rw [hD, Nat.zero_add]
    rw [hg, ih]
    generalize gatesV r0 = a
    generalize gS r = b
    generalize y.length = c
    lib_nat

theorem len_muxF (D : V) : forall (y : List Bool) (r : List V), y.length = r.length -> (Found.Pnp2768.muxF D y r).length = y.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: y, _ :: r, h => congrArg (· + 1) (len_muxF D y r (Nat.succ.inj h))

/-- Points' total length. -/
def totL : List (List Bool) -> Nat
  | [] => 0
  | y :: ys => y.length + totL ys

theorem gS_cstF0 (d : List Bool) : gS (cstF d) = 0 := Found.Pnp2700.gS_cstF d

/-- **The fill formulas have one gate per bit per point.** -/
theorem gS_firstF (k : Nat) (d : List Bool) (hd : d.length = k) : forall (ws : List Nat) (ys : List (List Bool)),
    ws.length = ys.length -> (forall y, List.Mem y ys -> y.length = k) ->
    gS (Found.Pnp2768.firstF d (rdF ws) ys) = totL ys /\ (Found.Pnp2768.firstF d (rdF ws) ys).length = k
  | [], [], _, _ => ⟨gS_cstF0 d, (Found.Pnp2771.len_cstF d).trans hd⟩
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | w :: ws, y :: ys, h, hk => by
    have ih := gS_firstF k d hd ws ys (Nat.succ.inj h) (fun z hz => hk z (.tail _ hz))
    have hy : y.length = (Found.Pnp2768.firstF d (rdF ws) ys).length := (hk y (.head _)).trans ih.2.symm
    show gS (Found.Pnp2768.muxF (FmV.var (.inr w)) y (Found.Pnp2768.firstF d (rdF ws) ys)) = y.length + totL ys /\
      (Found.Pnp2768.muxF (FmV.var (.inr w)) y (Found.Pnp2768.firstF d (rdF ws) ys)).length = k
    refine ⟨?_, (len_muxF _ y _ hy).trans (hk y (.head _))⟩
    rw [gS_muxF _ rfl y _ hy, ih.1, Nat.add_comm]

end Found.Pnp2773

#print axioms Found.Pnp2773.Z_ptE
#print axioms Found.Pnp2773.ptGad_size
#print axioms Found.Pnp2773.ar4
#print axioms Found.Pnp2773.ar5
#print axioms Found.Pnp2773.scan_size
#print axioms Found.Pnp2773.fill_size
#print axioms Found.Pnp2773.gS_cons
#print axioms Found.Pnp2773.gS_muxF
#print axioms Found.Pnp2773.len_muxF
#print axioms Found.Pnp2773.gS_cstF0
#print axioms Found.Pnp2773.gS_firstF
