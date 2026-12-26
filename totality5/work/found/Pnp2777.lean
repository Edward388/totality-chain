/-
  T330 piece 2777. found/Pnp2777 -- H67 path (i), piece K6f-21e7: the fill circuit on top of the round circuit.
  In the final circuit the points ps of the rounds sit on wires of a round circuit C0, so the context formulas EQ
  read wires of C0. fillH runs the search circuit and the scan of Pnp2775 on top of C0. Its output formulas give the
  fill point for the function read from the input and the context computed by C0 (fillH_val); C0 is a prefix of the
  whole circuit, so its wires keep their values (fillH_form, fillH_pres); and the size is the size of C0 plus the
  search and the scan (fillH_size), when EQ has no gates.
    * fillH, fillH_val, srC_form, fillH_form, fillH_pres, ptGad_sizeG, scanG_size, fillH_size.
  CIC dependence: none.
-/
import found.Pnp2775
import found.Pnp2776
namespace Found.Pnp2777
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB Z)
open Found.Pnp2700 (rbL)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (rdF)
open Found.Pnp2765 (rdB srC)
open Found.Pnp2767 (ptE)
open Found.Pnp2775 (scanG)

/-- The fill circuit on top of the circuit C0. -/
def fillH (n L : Nat) (C0 : Circ) (EQ : List V) (F : List Bool -> V) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) : Prod Circ (List V) :=
  let r := srC n L EQ Ch o L [] C0
  let s := scanG F r.2 Ce oe pts r.1
  (s.1, Found.Pnp2768.firstF d (rdF s.2) pts)

/-- **The fill point on top of C0.** -/
theorem fillH_val (x : Nat -> Bool) (n L : Nat) (C0 : Circ) (EQ : List V) (hEQ : rbL C0.length EQ)
    (F : List Bool -> V) (hF : forall y, RB 0 (F y))
    (pts : List (List Bool)) (k : Nat) (d : List Bool) (hd : d.length = k) (hk : forall y, List.Mem y pts -> y.length = k)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L EQ.length -> rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y pts -> forall z : List Bool, z.length = (ptE y (srC n L EQ Ch o L [] C0).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z) :
    mapL (evV (rdV x (evalC x (fillH n L C0 EQ F pts d Ch o Ce oe).1))) (fillH n L C0 EQ F pts d Ch o Ce oe).2 =
      Found.Pnp2640.firstD (fun y => evV (rdV x []) (F y))
        (toV L (Found.Pnp2759.srch (fun u => PrefL (pIn n L (mapL (evV (rdV x (evalC x C0))) EQ) u (L - u.length))) L [])) d pts := by
  have hw := Found.Pnp2771.srC_wires n L EQ Ch o L [] C0 (fun _ h => nomatch h)
  have hf := Found.Pnp2775.scanG_fill x F hF (srC n L EQ Ch o L [] C0).2 Ce oe pts (srC n L EQ Ch o L [] C0).1 k d hd hk hCe hw
  have hv := Found.Pnp2765.srC_val x n L EQ Ch o hCh (mapL (evV (rdV x (evalC x C0))) EQ) L [] C0
    (fun _ h => nomatch h) hEQ rfl (Nat.zero_add L)
  have hl : (srC n L EQ Ch o L [] C0).2.length = L := (Found.Pnp2771.srC_len n L EQ Ch o L [] C0).trans (Nat.zero_add L)
  show mapL (evV (rdV x (evalC x (scanG F (srC n L EQ Ch o L [] C0).2 Ce oe pts (srC n L EQ Ch o L [] C0).1).1)))
      (Found.Pnp2768.firstF d (rdF (scanG F (srC n L EQ Ch o L [] C0).2 Ce oe pts (srC n L EQ Ch o L [] C0).1).2) pts) = _
  rw [hf, hl, hv]
  rfl

theorem srC_form (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat) : forall (m : Nat) (ws : List Nat) (C1 : Circ),
    Exists fun R : Circ => (srC n L EQ Ch o m ws C1).1 = C1 ++ R
  | 0, _, C1 => ⟨[], Found.Pnp2769.appN C1⟩
  | m + 1, ws, C1 => by
    obtain ⟨R2, h2⟩ := srC_form n L EQ Ch o m _ (Found.Pnp2764.stepC n L m EQ ws C1 Ch o)
    have h1 : Exists fun R1 : Circ => Found.Pnp2764.stepC n L m EQ ws C1 Ch o = C1 ++ R1 := by
      unfold Found.Pnp2764.stepC Found.Pnp2697.qGad
      exact Found.Pnp2769.form3 _ _ _ _
    obtain ⟨R1, h1⟩ := h1
    refine ⟨R1 ++ R2, ?_⟩
    show (srC n L EQ Ch o m _ (Found.Pnp2764.stepC n L m EQ ws C1 Ch o)).1 = _
    rw [h2, h1, Found.Pnp2769.appA]

theorem fillH_form (n L : Nat) (C0 : Circ) (EQ : List V) (F : List Bool -> V) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    Exists fun R : Circ => (fillH n L C0 EQ F pts d Ch o Ce oe).1 = C0 ++ R := by
  obtain ⟨R1, h1⟩ := srC_form n L EQ Ch o L [] C0
  obtain ⟨R2, h2⟩ := Found.Pnp2775.scanG_form F (srC n L EQ Ch o L [] C0).2 Ce oe pts (srC n L EQ Ch o L [] C0).1
  refine ⟨R1 ++ R2, ?_⟩
  show (scanG F (srC n L EQ Ch o L [] C0).2 Ce oe pts (srC n L EQ Ch o L [] C0).1).1 = _
  rw [h2, h1, Found.Pnp2769.appA]

/-- **The wires of C0 keep their values.** -/
theorem fillH_pres (x : Nat -> Bool) (n L : Nat) (C0 : Circ) (EQ : List V) (F : List Bool -> V) (pts : List (List Bool))
    (d : List Bool) (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) (w : Nat) (hw : w < C0.length) :
    rdW (evalC x (fillH n L C0 EQ F pts d Ch o Ce oe).1) w = rdW (evalC x C0) w := by
  obtain ⟨R, hR⟩ := fillH_form n L C0 EQ F pts d Ch o Ce oe
  rw [hR]
  exact Found.Pnp2764.pres_app x C0 R w hw

theorem ptGad_sizeG (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (fy : V) (hfy : Found.Pnp314.gatesV fy = 0) :
    sizeC (Found.Pnp2767.ptGad C1 y ws Ch o fy) = sizeC C1 + ((ptE y ws).length + 1) + sizeC Ch + 4 := by
  unfold Found.Pnp2767.ptGad
  rw [Found.Pnp2693.size_app, Found.Pnp2697.qGad_size C1 _ Ch (Found.Pnp2773.Z_ptE y ws)]
  have hx : Found.Pnp314.gatesV (Found.Pnp2767.xorF (FmV.var (Sum.inr (C1.length + ((ptE y ws).length + 1) + o))) fy) = 3 := by
    show (0 + Found.Pnp314.gatesV fy + 1) + (0 + Found.Pnp314.gatesV fy + 1) + 1 = 3
    rw [hfy]
  show sizeC C1 + ((ptE y ws).length + 1) + sizeC Ch +
    (Found.Pnp314.gatesV (Found.Pnp2767.xorF (FmV.var (Sum.inr (C1.length + ((ptE y ws).length + 1) + o))) fy) + 1 + 0) = _
  rw [hx]

theorem scanG_size (F : List Bool -> V) (hF : forall y, Found.Pnp314.gatesV (F y) = 0) (ws : List Nat) (Ce : Circ) (oe : Nat) :
    forall (pts : List (List Bool)) (C1 : Circ),
    sizeC (scanG F ws Ce oe pts C1).1 = sizeC C1 + Found.Pnp2773.scS ws Ce pts
  | [], C1 => rfl
  | y :: ys, C1 => by
    show sizeC (scanG F ws Ce oe ys (Found.Pnp2767.ptGad C1 y ws Ce oe (F y))).1 =
      sizeC C1 + ((ptE y ws).length + 1 + sizeC Ce + 4 + Found.Pnp2773.scS ws Ce ys)
    rw [scanG_size F hF ws Ce oe ys, ptGad_sizeG C1 y ws Ce oe (F y) (hF y)]
    generalize (ptE y ws).length = p
    generalize sizeC Ce = e
    generalize sizeC C1 = a
    generalize Found.Pnp2773.scS ws Ce ys = s
    lib_nat

/-- **The size of the fill circuit on top of C0.** -/
theorem fillH_size (n L : Nat) (C0 : Circ) (EQ : List V) (hZ : Z EQ) (F : List Bool -> V)
    (hF : forall y, Found.Pnp314.gatesV (F y) = 0) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    sizeC (fillH n L C0 EQ F pts d Ch o Ce oe).1 =
      sizeC C0 + L * (Found.Pnp2763.pLen n L EQ.length + 1 + sizeC Ch + 1) + Found.Pnp2773.scS (srC n L EQ Ch o L [] C0).2 Ce pts := by
  show sizeC (scanG F (srC n L EQ Ch o L [] C0).2 Ce oe pts (srC n L EQ Ch o L [] C0).1).1 = _
  rw [scanG_size F hF, Found.Pnp2766.srC_size n L EQ Ch o hZ L [] C0 (Nat.zero_add L)]

end Found.Pnp2777

#print axioms Found.Pnp2777.fillH_val
#print axioms Found.Pnp2777.srC_form
#print axioms Found.Pnp2777.fillH_form
#print axioms Found.Pnp2777.fillH_pres
#print axioms Found.Pnp2777.ptGad_sizeG
#print axioms Found.Pnp2777.scanG_size
#print axioms Found.Pnp2777.fillH_size
