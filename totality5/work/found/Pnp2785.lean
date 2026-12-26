/-
  T330 piece 2785. found/Pnp2785 -- H67 path (i), piece K6f-21g: the yes side of the final decision.
  If f has a good circuit V of size s0 that is right on every point of length n + 1, then by hallE_W (Pnp2668)
  some witness circuit toV L w in RW n L L has the same votes, and w is a string of length L with goodB; so for any
  set Q of points of length n + 1 the decision Ext L (QW n L f Q) [] holds (cons_yes), and PrefL with the empty
  prefix accepts the honest input of Q (dec_yes). With cons_no (Pnp2783) the decision separates "f has a circuit of
  size s0" from "every circuit of size L errs on pts".
    * mem_inl, rw_str, cons_yes, dec_yes.
  CIC dependence: none.
-/
import found.Pnp2783
namespace Found.Pnp2785
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp2512 (NG)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2665 (RW toV goodB)
open Found.Pnp2673 (pairsOf)
open Found.Pnp2759 (Ext)
open Found.Pnp2760 (QW)
open Found.Pnp2761 (PrefL pIn)

theorem mem_inl (p : List Bool) : forall l : List (List Bool), List.Mem p l -> Found.Pnp8.InL p l
  | _ :: _, .head _ => Or.inl rfl
  | _ :: l, .tail _ h => Or.inr (mem_inl p l h)

/-- A member of RW is toV of a good string of length L. -/
theorem rw_str (n L : Nat) (V : Prod (List NG) Nat) (hV : List.Mem V (RW n L L)) :
    Exists fun w : List Bool => w.length = L /\ goodB n L (toV L w) = true /\ toV L w = V := by
  obtain ⟨w, hw, e⟩ := Found.Pnp2722.mem_map_inv (toV L) _ V hV
  have hm := Found.Pnp2607.mem_filt _ _ w hw
  exact ⟨w, Found.Pnp8.allBits_len L w (mem_inl w _ hm.1), hm.2, e⟩

/-- **The yes side: a circuit of size s0 for f makes the decision true on any points.** -/
theorem cons_yes (n s0 L : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) (f : List Bool -> Bool)
    (V : Prod (List NG) Nat) (hV : GoodR (n + 1) s0 V) (hf : forall y : List Bool, y.length = n + 1 -> votes y V = f y)
    (Q : List (List Bool)) (hQ : forall y, List.Mem y Q -> y.length = n + 1) :
    Ext L (QW n L f Q) [] := by
  obtain ⟨V', hV', hs⟩ := Found.Pnp2668.hallE_W n s0 L hL V hV
  obtain ⟨w, hwl, hg, e⟩ := rw_str n L V' hV'
  refine ⟨w, hwl, hg, ?_⟩
  show rightAll f Q (toV L w) = true
  rw [e]
  exact Found.Pnp2662.rightAll_of f V' Q (fun y hy => (hs y (hQ y hy)).trans (hf y (hQ y hy)))

theorem dec_yes (n s0 L : Nat) (hL : (2 * s0 + 1) * (n + 1 + s0) ≤ L) (f : List Bool -> Bool)
    (V : Prod (List NG) Nat) (hV : GoodR (n + 1) s0 V) (hf : forall y : List Bool, y.length = n + 1 -> votes y V = f y)
    (Q : List (List Bool)) (hQ : forall y, List.Mem y Q -> y.length = n + 1) :
    PrefL (pIn n L (enc (tr (pairsOf f Q).length) (Found.Pnp2629.pchain (pairsOf f Q))) [] L) = true :=
  (Found.Pnp2783.dec_iff n L f Q).mpr (cons_yes n s0 L hL f V hV hf Q hQ)

end Found.Pnp2785

#print axioms Found.Pnp2785.mem_inl
#print axioms Found.Pnp2785.rw_str
#print axioms Found.Pnp2785.cons_yes
#print axioms Found.Pnp2785.dec_yes
