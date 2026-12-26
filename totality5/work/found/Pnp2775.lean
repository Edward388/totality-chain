/-
  T330 piece 2775. found/Pnp2775 -- H67 path (i), piece K6f-21e6: the scan with the comparison bits read from input.
  In the final circuit the function f is its input (the truth table), so the comparison bit f y of a point is a
  formula F y reading the input, not a constant. scanG is the scan of Pnp2769 with formulas F y that read no wire
  (RB 0). Its disagreement wires carry xor (votes y V) (value of F y) (scanG_val), and the fill formulas give firstD
  of the function y |-> value of F y (scanG_fill). The fill circuit fillG of Pnp2771 then takes the context as
  formulas EQ reading the input too (fillG_val): its output is the fill point for the function read from the input.
    * rb0, ev0, scanG, scanG_form, scanG_pres, scanG_val, scanG_fill, fillG, fillG_val.
  CIC dependence: none.
-/
import found.Pnp2773
namespace Found.Pnp2775
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2697 (qGad)
open Found.Pnp2700 (rbL)
open Found.Pnp2600 (votes)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (rdF)
open Found.Pnp2765 (rdB srC)
open Found.Pnp2767 (ptE ptGad)

theorem rb0 (K : Nat) (f : V) (h : RB 0 f) : RB K f := Found.Pnp2696.rb_ext 0 K (Nat.zero_le K) f h

theorem ev0 (x : Nat -> Bool) (vs : List Bool) (f : V) (h : RB 0 f) : evV (rdV x vs) f = evV (rdV x []) f :=
  Found.Pnp2696.ev_ext x [] vs f h

/-- The scan with comparison formulas F y. -/
def scanG (F : List Bool -> V) (ws : List Nat) (Ch : Circ) (o : Nat) : List (List Bool) -> Circ -> Prod Circ (List Nat)
  | [], C1 => (C1, [])
  | y :: ys, C1 =>
    let r := scanG F ws Ch o ys (ptGad C1 y ws Ch o (F y))
    (r.1, (qGad C1 (ptE y ws) Ch).length :: r.2)

theorem scanG_form (F : List Bool -> V) (ws : List Nat) (Ch : Circ) (o : Nat) :
    forall (pts : List (List Bool)) (C1 : Circ), Exists fun R : Circ => (scanG F ws Ch o pts C1).1 = C1 ++ R
  | [], C1 => ⟨[], Found.Pnp2769.appN C1⟩
  | y :: ys, C1 => by
    obtain ⟨R1, h1⟩ := Found.Pnp2769.ptGad_form C1 y ws Ch o (F y)
    obtain ⟨R2, h2⟩ := scanG_form F ws Ch o ys (ptGad C1 y ws Ch o (F y))
    refine ⟨R1 ++ R2, ?_⟩
    show (scanG F ws Ch o ys (ptGad C1 y ws Ch o (F y))).1 = _
    rw [h2, h1, Found.Pnp2769.appA]

theorem scanG_pres (x : Nat -> Bool) (F : List Bool -> V) (ws : List Nat) (Ch : Circ) (o : Nat)
    (pts : List (List Bool)) (C1 : Circ) (w : Nat) (hw : w < C1.length) :
    rdW (evalC x (scanG F ws Ch o pts C1).1) w = rdW (evalC x C1) w := by
  obtain ⟨R, hR⟩ := scanG_form F ws Ch o pts C1
  rw [hR]
  exact Found.Pnp2764.pres_app x C1 R w hw

/-- **The disagreement wires with input comparison bits.** -/
theorem scanG_val (x : Nat -> Bool) (F : List Bool -> V) (hF : forall y, RB 0 (F y)) (ws : List Nat) (Ch : Circ) (o : Nat) :
    forall (pts : List (List Bool)) (C1 : Circ),
    (forall y, List.Mem y pts -> forall z : List Bool, z.length = (ptE y ws).length ->
      rdW (evalC (asg z) Ch) o = Found.Pnp2629.evB z) ->
    (forall w, List.Mem w ws -> w < C1.length) ->
    rdB (evalC x (scanG F ws Ch o pts C1).1) (scanG F ws Ch o pts C1).2 =
      mapL (fun y => xor (votes y (toV ws.length (rdB (evalC x C1) ws))) (evV (rdV x []) (F y))) pts
  | [], _, _, _ => rfl
  | y :: ys, C1, hCh, hw => by
    have hC2 := Found.Pnp2767.len_ptGad C1 y ws Ch o (F y)
    have hle := Found.Pnp2765.le_qGad C1 (ptE y ws) Ch
    have hw2 : forall w, List.Mem w ws -> w < (ptGad C1 y ws Ch o (F y)).length := fun w h => by
      rw [hC2]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (hw w h)) hle)
    have hD : (qGad C1 (ptE y ws) Ch).length < (ptGad C1 y ws Ch o (F y)).length := by
      rw [hC2]; exact Nat.lt_succ_self _
    obtain ⟨R1, h1⟩ := Found.Pnp2769.ptGad_form C1 y ws Ch o (F y)
    have hws : rdB (evalC x (ptGad C1 y ws Ch o (F y))) ws = rdB (evalC x C1) ws := by
      rw [h1]; exact Found.Pnp2769.rdB_pres x C1 R1 ws hw
    have ih := scanG_val x F hF ws Ch o ys (ptGad C1 y ws Ch o (F y)) (fun z hz => hCh z (.tail _ hz)) hw2
    rw [hws] at ih
    show rdW (evalC x (scanG F ws Ch o ys (ptGad C1 y ws Ch o (F y))).1) (qGad C1 (ptE y ws) Ch).length ::
        rdB (evalC x (scanG F ws Ch o ys (ptGad C1 y ws Ch o (F y))).1)
          (scanG F ws Ch o ys (ptGad C1 y ws Ch o (F y))).2 = _
    rw [ih, scanG_pres x F ws Ch o ys _ _ hD,
      Found.Pnp2767.ptGad_val x C1 y ws Ch o (F y) (hCh y (.head _)) hw (rb0 _ _ (hF y)), ev0 x _ (F y) (hF y)]
    rfl

/-- **The fill formulas give the fill point of the function read from the input.** -/
theorem scanG_fill (x : Nat -> Bool) (F : List Bool -> V) (hF : forall y, RB 0 (F y)) (ws : List Nat) (Ch : Circ) (o : Nat)
    (pts : List (List Bool)) (C1 : Circ) (k : Nat) (d : List Bool) (hd : d.length = k)
    (hk : forall y, List.Mem y pts -> y.length = k)
    (hCh : forall y, List.Mem y pts -> forall z : List Bool, z.length = (ptE y ws).length ->
      rdW (evalC (asg z) Ch) o = Found.Pnp2629.evB z)
    (hw : forall w, List.Mem w ws -> w < C1.length) :
    mapL (evV (rdV x (evalC x (scanG F ws Ch o pts C1).1))) (Found.Pnp2768.firstF d (rdF (scanG F ws Ch o pts C1).2) pts) =
      Found.Pnp2640.firstD (fun y => evV (rdV x []) (F y)) (toV ws.length (rdB (evalC x C1) ws)) d pts := by
  rw [Found.Pnp2768.ev_firstF _ k d hd _ pts hk, Found.Pnp2764.mapL_rdF]
  have hv : mapL (fun w => rdV x (evalC x (scanG F ws Ch o pts C1).1) (.inr w)) (scanG F ws Ch o pts C1).2 =
      mapL (fun y => xor (votes y (toV ws.length (rdB (evalC x C1) ws))) (evV (rdV x []) (F y))) pts :=
    scanG_val x F hF ws Ch o pts C1 hCh hw
  rw [hv, Found.Pnp2768.firstD_B]

/-- The fill circuit with the context and the comparison bits as input formulas. -/
def fillG (n L : Nat) (EQ : List V) (F : List Bool -> V) (pts : List (List Bool)) (d : List Bool) (Ch : Circ) (o : Nat)
    (Ce : Circ) (oe : Nat) : Prod Circ (List V) :=
  let r := srC n L EQ Ch o L [] []
  let s := scanG F r.2 Ce oe pts r.1
  (s.1, Found.Pnp2768.firstF d (rdF s.2) pts)

/-- **The fill circuit reading the function from the input.** -/
theorem fillG_val (x : Nat -> Bool) (n L : Nat) (EQ : List V) (hEQ : rbL 0 EQ) (F : List Bool -> V) (hF : forall y, RB 0 (F y))
    (pts : List (List Bool)) (k : Nat) (d : List Bool) (hd : d.length = k) (hk : forall y, List.Mem y pts -> y.length = k)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L EQ.length -> rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y pts -> forall z : List Bool, z.length = (ptE y (srC n L EQ Ch o L [] []).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z) :
    mapL (evV (rdV x (evalC x (fillG n L EQ F pts d Ch o Ce oe).1))) (fillG n L EQ F pts d Ch o Ce oe).2 =
      Found.Pnp2640.firstD (fun y => evV (rdV x []) (F y))
        (toV L (Found.Pnp2759.srch (fun u => PrefL (pIn n L (mapL (evV (rdV x [])) EQ) u (L - u.length))) L [])) d pts := by
  have hw := Found.Pnp2771.srC_wires n L EQ Ch o L [] [] (fun _ h => nomatch h)
  have hf := scanG_fill x F hF (srC n L EQ Ch o L [] []).2 Ce oe pts (srC n L EQ Ch o L [] []).1 k d hd hk hCe hw
  have hv := Found.Pnp2765.srC_val x n L EQ Ch o hCh (mapL (evV (rdV x [])) EQ) L [] []
    (fun _ h => nomatch h) hEQ rfl (Nat.zero_add L)
  have hl : (srC n L EQ Ch o L [] []).2.length = L := (Found.Pnp2771.srC_len n L EQ Ch o L [] []).trans (Nat.zero_add L)
  show mapL (evV (rdV x (evalC x (scanG F (srC n L EQ Ch o L [] []).2 Ce oe pts (srC n L EQ Ch o L [] []).1).1)))
      (Found.Pnp2768.firstF d (rdF (scanG F (srC n L EQ Ch o L [] []).2 Ce oe pts (srC n L EQ Ch o L [] []).1).2) pts) = _
  rw [hf, hl, hv]
  rfl

end Found.Pnp2775

#print axioms Found.Pnp2775.rb0
#print axioms Found.Pnp2775.ev0
#print axioms Found.Pnp2775.scanG_form
#print axioms Found.Pnp2775.scanG_pres
#print axioms Found.Pnp2775.scanG_val
#print axioms Found.Pnp2775.scanG_fill
#print axioms Found.Pnp2775.fillG_val
