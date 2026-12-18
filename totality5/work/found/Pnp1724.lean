/-
  T330 piece 1724. found/Pnp1724 -- one honest item field list exists (route (a)-2, PNP_MAP note 91
  progress 373, completeness step H6v-4): for the node u + 1 of the IRM run there is a field list of
  2 + (8 T + 2 T) fields of width W of the form itF (bitsW W (u + 1)) (bitsW W (PCt u)) recs
  (roL fK fH T) (Pnp1721), with the readout fields fK r = bitsW W (kk r (u + 1)) and fH r = bitsW W
  (binV (hv1 r (u + 1))), whose 8 T record fields meet RecOk for the honest values hv1 .. hv5 at the
  node, exactly the hypothesis hrec of hon_item_true (Pnp1720): recs_honR (Pnp1707) with the claimed
  high chunks hv2 at cn of the claims and the window lengths hv3 (bounded by win_hL, Pnp1710).

  ItemOk, allW_roL, item_ex.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1720
import found.Pnp1721
import found.Pnp1723

namespace Found.Pnp1724

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1385 (bitsW)
open Found.Pnp1653 (nthL AllW)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1708 (hv1 hv2 hv3 hv4 hv5)
open Found.Pnp1709 (cn)
open Found.Pnp1713 (kk)
open Found.Pnp1718 (PCt)
open Found.Pnp1721 (itF roL)

/-- The honest item field list of node u + 1. -/
def ItemOk (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V T : Nat) (c : Cfg) (u : Nat)
    (Fv : List (List Bool)) : Prop :=
  Exists fun recs : List (List Bool) =>
    Fv = itF (bitsW W (u + 1)) (bitsW W (PCt mw xw p b c u)) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (u + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (u + 1)))) T) /\
    recs.length = 8 * T /\
    forall i, i < T -> Found.Pnp1676.RecOk (hv4 mw xw p b s V c i (u + 1)) (hv5 mw xw p b s V c i (u + 1))
      (hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (u + 1) i))) (hv2 mw xw p b s W c i (u + 1))
      (hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (u + 1) i))) (hv1 mw xw p b s W c i (u + 1))
      (hv3 mw xw p b s W c i (u + 1)) (fun j => nthL recs (8 * i + j))

theorem allW_roL (W : Nat) (f g : Nat -> List Bool) (hf : forall r, (f r).length = W) (hg : forall r, (g r).length = W) :
    forall n, AllW W (roL f g n)
  | 0 => trivial
  | n + 1 => Found.Pnp1674.allW_app W _ _ (allW_roL W f g hf hg n) ⟨hf n, hg n, trivial⟩

theorem item_ex (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V T : Nat) (c : Cfg) (u : Nat)
    (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W)) :
    Exists fun Fv : List (List Bool) => Fv.length = 2 + (8 * T + 2 * T) /\ AllW W Fv /\
      ItemOk mw xw p b s W V T c u Fv := by
  obtain ⟨recs, lr, wr, okr⟩ := Found.Pnp1707.recs_honR mw xw p b s W T c (u + 1) V
    (fun i => hv3 mw xw p b s W c i (u + 1)) hb h1 hW hS hB
    (fun i _ => Found.Pnp1710.win_hL mw xw p b s W c i (u + 1) hS)
    (fun i => hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (u + 1) i)))
    (fun i => hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (u + 1) i)))
    (fun i w' e => by show hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (u + 1) i)) = _; rw [e]; rfl)
    (fun i w' e => by show hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (u + 1) i)) = _; rw [e]; rfl)
  have wro := allW_roL W (fun r => bitsW W (kk mw xw p b s c r (u + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (u + 1))))
    (fun r => Found.Pnp1385.len_bitsW W _) (fun r => Found.Pnp1385.len_bitsW W _) T
  refine ⟨_, ?_, ?_, recs, rfl, lr, okr⟩
  · show (recs ++ roL _ _ T).length + 1 + 1 = _
    rw [Found.Pnp1674.len_appL, lr, Found.Pnp1721.len_roL]
    generalize 8 * T = A; generalize 2 * T = B
    lib_nat
  · exact ⟨Found.Pnp1385.len_bitsW W _, Found.Pnp1385.len_bitsW W _, Found.Pnp1674.allW_app W _ _ wr wro⟩

end Found.Pnp1724

#print axioms Found.Pnp1724.allW_roL
#print axioms Found.Pnp1724.item_ex
