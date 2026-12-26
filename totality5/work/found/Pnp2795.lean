/-
  T330 piece 2795. found/Pnp2795 -- H67 path (i), piece K6f-21j1: the fill formulas read only earlier wires.
  The disagreement wires of the scan (scanG, Pnp2775) lie below the length of the scanned circuit (scanG_wires).
  Formulas built from wires below K by muxF, firstF and selF read only wires below K (rb_muxF, rb_firstF, rb_selF),
  and the table formulas tbF read only the input. So the fill formulas FF and the value formula vF of the fill circuit
  (fillH, fillHV) read only wires of fillH (rb_fill): they can be appended as gates (addR of Pnp2789).
    * len_le_app, scanG_wires, rb_muxF, rb_firstF, rb_selF, rb_tbF, rb_fill.
  CIC dependence: none.
-/
import found.Pnp2793
namespace Found.Pnp2795
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp2696 (V RB)
open Found.Pnp2700 (rbL)

theorem len_le_app (A R : Circ) : A.length ≤ (A ++ R).length := by
  rw [Found.Pnp2621.len_app']
  exact Nat.le_add_right _ _

theorem scanG_wires (F : List Bool -> V) (ws : List Nat) (Ch : Circ) (o : Nat) :
    forall (pts : List (List Bool)) (C1 : Circ) (w : Nat), List.Mem w (Found.Pnp2775.scanG F ws Ch o pts C1).2 ->
      w < (Found.Pnp2775.scanG F ws Ch o pts C1).1.length
  | [], _, _, h => nomatch h
  | y :: ys, C1, w, h => by
    have hD : (Found.Pnp2697.qGad C1 (Found.Pnp2767.ptE y ws) Ch).length < (Found.Pnp2767.ptGad C1 y ws Ch o (F y)).length := by
      rw [Found.Pnp2767.len_ptGad C1 y ws Ch o (F y)]; exact Nat.lt_succ_self _
    obtain ⟨R, hR⟩ := Found.Pnp2775.scanG_form F ws Ch o ys (Found.Pnp2767.ptGad C1 y ws Ch o (F y))
    cases h with
    | head =>
      show (Found.Pnp2697.qGad C1 (Found.Pnp2767.ptE y ws) Ch).length <
        (Found.Pnp2775.scanG F ws Ch o ys (Found.Pnp2767.ptGad C1 y ws Ch o (F y))).1.length
      rw [hR]
      exact Nat.lt_of_lt_of_le hD (len_le_app _ R)
    | tail _ h' => exact scanG_wires F ws Ch o ys _ w h'

theorem rb_muxF (K : Nat) (D : V) (hD : RB K D) : forall (y : List Bool) (r : List V), rbL K r -> rbL K (Found.Pnp2768.muxF D y r)
  | [], [], _ => fun _ h => nomatch h
  | [], _ :: _, _ => fun _ h => nomatch h
  | _ :: _, [], _ => fun _ h => nomatch h
  | c :: y, r0 :: r, hr => fun f hf => by
    cases hf with
    | head =>
      cases c with
      | true => exact ⟨hD, hr r0 (.head _)⟩
      | false => exact ⟨hD, hr r0 (.head _)⟩
    | tail _ h' => exact rb_muxF K D hD y r (fun g hg => hr g (.tail _ hg)) f h'

theorem rb_firstF (K : Nat) (d : List Bool) : forall (Ds : List V) (ys : List (List Bool)), rbL K Ds -> rbL K (Found.Pnp2768.firstF d Ds ys)
  | [], [], _ => Found.Pnp2700.rb_cstF K d
  | [], _ :: _, _ => Found.Pnp2700.rb_cstF K d
  | _ :: _, [], _ => Found.Pnp2700.rb_cstF K d
  | D :: Ds, y :: ys, h => rb_muxF K D (h D (.head _)) y _ (rb_firstF K d Ds ys (fun g hg => h g (.tail _ hg)))

theorem rb_selF (K : Nat) (Dv : V) (hv : RB K Dv) (F : List Bool -> V) (hF : forall y, RB K (F y)) :
    forall (Ds : List V) (ys : List (List Bool)), rbL K Ds -> RB K (Found.Pnp2787.selF Dv F Ds ys)
  | [], [], _ => hv
  | [], _ :: _, _ => hv
  | _ :: _, [], _ => hv
  | D :: Ds, y :: ys, h => ⟨⟨h D (.head _), hF y⟩, ⟨h D (.head _), rb_selF K Dv hv F hF Ds ys (fun g hg => h g (.tail _ hg))⟩⟩

theorem rb_tbF (K base : Nat) (y : List Bool) : RB K (Found.Pnp2781.tbF base y) := True.intro

/-- **The fill formulas and the value formula read only wires of the fill circuit.** -/
theorem rb_fill (n L base : Nat) (C0 : Circ) (EQ : List V) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) :
    rbL (Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1.length
      ((Found.Pnp2777.fillH n L C0 EQ (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2 ++
        [Found.Pnp2787.fillHV n L base C0 EQ pts d Ch o Ce oe]) := by
  have hw := scanG_wires (Found.Pnp2781.tbF base) (Found.Pnp2765.srC n L EQ Ch o L [] C0).2 Ce oe pts
    (Found.Pnp2765.srC n L EQ Ch o L [] C0).1
  have hr := Found.Pnp2765.rb_rdF _ _ hw
  apply Found.Pnp2700.rb_app2
  · exact rb_firstF _ d _ pts hr
  · intro f hf
    cases hf with
    | head => exact rb_selF _ _ (rb_tbF _ base d) _ (rb_tbF _ base) _ pts hr
    | tail _ h' => exact nomatch h'

end Found.Pnp2795

#print axioms Found.Pnp2795.len_le_app
#print axioms Found.Pnp2795.scanG_wires
#print axioms Found.Pnp2795.rb_muxF
#print axioms Found.Pnp2795.rb_firstF
#print axioms Found.Pnp2795.rb_selF
#print axioms Found.Pnp2795.rb_tbF
#print axioms Found.Pnp2795.rb_fill
