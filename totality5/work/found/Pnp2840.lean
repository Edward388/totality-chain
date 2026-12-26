/-
  T330 piece 2840. found/Pnp2840 -- H67 path (i), piece K6f-23f6e4: the length of the final query.
  The final query of the deciding circuit (Pnp2797.fullR) reads the round records R2 and one more record recR for the
  fill point. That record holds |FF| wires, and the fill outputs FF have n + 1 formulas when the points and the default
  d have length n + 1 (Pnp2773.gS_firstF); so every record holds n + 1 wires (rec_len), the context has length
  qlen n (|R2| + 1) (Pnp2736.len_QV), and the final query has length pLen n L (qlen n (|R2| + 1)) (final_len, from
  Pnp2764.len_pInF). With |R2| = t0 (Pnp2834) this is the final query term of full_size (Pnp2833).
    * rec_len, final_len.
  CIC dependence: none.
-/
import found.Pnp2839
namespace Found.Pnp2840
set_option autoImplicit false
open Found.Pnp679 (Circ)
open Found.Pnp2696 (V QF)
open Found.Pnp2764 (pInF)
open Found.Pnp2789 (recR)

theorem rec_len (n L base : Nat) (R1 : Circ) (R2 : List (Prod (List Nat) Nat)) (pts : List (List Bool)) (d : List Bool)
    (hd : d.length = n + 1) (hk : forall y, List.Mem y pts -> y.length = n + 1) (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    (recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1 (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2).1.length = n + 1 := by
  unfold recR
  rw [Found.Pnp2711.len_rngC, Found.Pnp2694.len_mapL]
  exact (Found.Pnp2773.gS_firstF (n + 1) d hd _ pts
    (Found.Pnp2838.len_scanG (Found.Pnp2781.tbF base) _ Ce oe pts _) hk).2

/-- **The final query has length pLen n L (qlen n (|R2| + 1)).** -/
theorem final_len (n L base : Nat) (R1 : Circ) (R2 : List (Prod (List Nat) Nat)) (hR2 : forall p, List.Mem p R2 -> p.1.length = n + 1)
    (pts : List (List Bool)) (d : List Bool)
    (hd : d.length = n + 1) (hk : forall y, List.Mem y pts -> y.length = n + 1) (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    (pInF n L (QF ((R2 ++ [recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1 (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L).length =
      Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n (R2.length + 1)) := by
  rw [Found.Pnp2764.len_pInF n L _ [] L (Nat.zero_add L)]
  have hR : forall p, List.Mem p (R2 ++ [recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1 (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2]) -> p.1.length = n + 1 := by
    intro p hp
    cases Found.Pnp2691.mem_app_inv _ _ _ hp with
    | inl h => exact hR2 p h
    | inr h =>
      cases h with
      | head => exact rec_len n L base R1 R2 pts d hd hk Ch o Ce oe
      | tail _ h' => exact nomatch h'
  rw [Found.Pnp2736.len_QV n _ hR, Found.Pnp2726.len_app1]

end Found.Pnp2840

#print axioms Found.Pnp2840.rec_len
#print axioms Found.Pnp2840.final_len
