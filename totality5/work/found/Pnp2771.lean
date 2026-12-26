/-
  T330 piece 2771. found/Pnp2771 -- H67 path (i), piece K6f-21e4: the fill point as one circuit.
  fillC runs the search circuit srC of Pnp2765 from the empty prefix, with the context Qps f ps as constant formulas,
  then the scan circuit scanC of Pnp2769 over the found witness bits, and returns the fill formulas firstF. Their
  value is the fill point firstD f (toV L (srch (Pq n L f ps) L [])) d pts of Pnp2758 (fill_val), whatever the
  input: the circuit is constant once f and ps are fixed. It needs the PrefL circuit right at length
  pLen n L |Qps f ps| and the evaluator circuit right at the lengths of the point questions.
    * srC_len, srC_wires, len_cstF, fillC, fill_val.
  CIC dependence: none.
-/
import found.Pnp2769
import found.Pnp2770
namespace Found.Pnp2771
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2700 (cstF)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL)
open Found.Pnp2764 (rdF)
open Found.Pnp2765 (rdB srC)
open Found.Pnp2767 (ptE)
open Found.Pnp2769 (scanC)

theorem srC_len (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat) : forall (m : Nat) (ws : List Nat) (C1 : Circ),
    (srC n L EQ Ch o m ws C1).2.length = ws.length + m
  | 0, _, _ => rfl
  | m + 1, ws, C1 => by
    show (srC n L EQ Ch o m _ _).2.length = _
    rw [srC_len n L EQ Ch o m _ _, Found.Pnp2621.len_app']
    show ws.length + 1 + m = ws.length + (m + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 m]

theorem srC_wires (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat) : forall (m : Nat) (ws : List Nat) (C1 : Circ),
    (forall w, List.Mem w ws -> w < C1.length) ->
    forall w, List.Mem w (srC n L EQ Ch o m ws C1).2 -> w < (srC n L EQ Ch o m ws C1).1.length
  | 0, _, _, hw => hw
  | m + 1, ws, C1, hw => by
    have hlenG := Found.Pnp2764.len_stepC n L m EQ ws C1 Ch o
    have hC1 := Found.Pnp2765.le_qGad C1 (Found.Pnp2764.pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch
    exact srC_wires n L EQ Ch o m _ _ (fun w hw' => by
      cases Found.Pnp2691.mem_app_inv w ws _ hw' with
      | inl h => rw [hlenG]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (hw w h)) hC1)
      | inr h =>
        cases h with
        | head => rw [hlenG]; exact Nat.lt_succ_self _
        | tail _ h' => exact nomatch h')

theorem len_cstF (b : List Bool) : (cstF b).length = b.length := Found.Pnp2694.len_mapL _ b

/-- The fill circuit and its output formulas. -/
def fillC (n L : Nat) (f : List Bool -> Bool) (ps pts : List (List Bool)) (d : List Bool) (Ch : Circ) (o : Nat)
    (Ce : Circ) (oe : Nat) : Prod Circ (List V) :=
  let r := srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []
  let s := scanC f r.2 Ce oe pts r.1
  (s.1, Found.Pnp2768.firstF d (rdF s.2) pts)

/-- **The fill circuit computes the fill point.** -/
theorem fill_val (x : Nat -> Bool) (n L : Nat) (f : List Bool -> Bool) (ps pts : List (List Bool)) (k : Nat)
    (d : List Bool) (hd : d.length = k) (hk : forall y, List.Mem y pts -> y.length = k)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (Found.Pnp2762.Qps f ps).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y pts -> forall z : List Bool,
      z.length = (ptE y (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z) :
    mapL (evV (rdV x (evalC x (fillC n L f ps pts d Ch o Ce oe).1))) (fillC n L f ps pts d Ch o Ce oe).2 =
      Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) d pts := by
  have hw := srC_wires n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] [] (fun _ h => nomatch h)
  have hf := Found.Pnp2769.scan_fill x f (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2 Ce oe pts
    (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).1 k d hd hk hCe hw
  have hv := Found.Pnp2765.srC_val x n L (cstF (Found.Pnp2762.Qps f ps)) Ch o
    (fun y hy => hCh y (by rw [hy, len_cstF])) (Found.Pnp2762.Qps f ps) L [] []
    (fun _ h => nomatch h) (Found.Pnp2700.rb_cstF _ _) (Found.Pnp2700.mapL_cstF _ _) (Nat.zero_add L)
  have hl : (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2.length = L :=
    (srC_len n L _ Ch o L [] []).trans (Nat.zero_add L)
  show mapL (evV (rdV x (evalC x (scanC f (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2 Ce oe pts
      (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).1).1)))
      (Found.Pnp2768.firstF d (rdF (scanC f (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).2 Ce oe pts
      (srC n L (cstF (Found.Pnp2762.Qps f ps)) Ch o L [] []).1).2) pts) = _
  rw [hf, hl, hv]
  rfl

end Found.Pnp2771

#print axioms Found.Pnp2771.srC_len
#print axioms Found.Pnp2771.srC_wires
#print axioms Found.Pnp2771.len_cstF
#print axioms Found.Pnp2771.fill_val
