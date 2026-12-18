/-
  T330 piece 1806. found/Pnp1806 -- the source range fact of a node from its goal check (route (a)-2,
  PNP_MAP note 91 progress 463, completeness step H9d1e12d): the goal check of block j + 1 fixes, for
  register r, the length field n by hlo (the window bottom of the skeleton is the segment bottom plus
  n) and compares the window reads with the claimed source cells (hsrc). With the true skeleton up to
  j + 1 the window bottom is beta, so lowS + n = beta (lo_true), and with the reads made true by
  rdc_true (Pnp1805) the compared source range holds the true cells of the register after the block
  (src_goal, through src_true of Pnp1804). These are the hypotheses hn and h1 of okOC_src (Pnp1803).

  lo_true, src_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1805

namespace Found.Pnp1806

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp690 (look)
open Found.Pnp672 (cellB)
open Found.Pnp731 (nthC)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP nthP_skL)
open Found.Pnp743 (rdC)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS)
open Found.Pnp1254 (skT)
open Found.Pnp1261 (v2)
open Found.Pnp1279 (vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1786 (RdV)

theorem lo_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (w r n : Nat) (hr : r < k) (hw : H w = skT mw xw p b sz c k w)
    (hlo : segI sz (nthP (H w) r).1 * sz + n = (nthP (H w) r).1) :
    lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w := by
  have e : (nthP (H w) r).1 = beta mw xw p b sz c r w := by
    rw [hw, show skT mw xw p b sz c k w = Found.Pnp740.skL _ k from rfl, nthP_skL _ k r hr]
  rw [e] at hlo
  exact hlo

theorem src_goal (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (k : Nat) (H : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (G : Nat -> V2)
    (w : List (Prod Nat V2)) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r n kk : Nat) (hr : r < k)
    (L : List (Option Bool))
    (hall : forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = G e.1) (hc : CovW (prP k C) J w (j + 1))
    (hH : forall u, u <= j + 1 -> H u = skT mw xw p b sz c k u)
    (hT : forall u, u < j + 1 -> RdV k (G u) (v2 mw xw p b sz c k u))
    (hlo : segI sz (nthP (H (j + 1)) r).1 * sz + n = (nthP (H (j + 1)) r).1)
    (hsrc : forall e, e < n ->
      rdC c sz H (mapFst (look (vw d J G w) (prP k C (j + 1)))) (j + 1) r (segI sz (nthP (H (j + 1)) r).1 * sz + e) =
        nthC L (kk + e)) :
    lowS mw xw p b sz c r (j + 1) + n = beta mw xw p b sz c r (j + 1) /\
    forall e, e < n -> cellB ((St mw xw p b c (j + 1 + 1)).regs r) (lowS mw xw p b sz c r (j + 1) + e) = nthC L (kk + e) := by
  have hn := lo_true mw xw p b sz c k H (j + 1) r n hr (hH (j + 1) (Nat.le_refl _)) hlo
  have e' : (nthP (H (j + 1)) r).1 = beta mw xw p b sz c r (j + 1) := by
    rw [hH (j + 1) (Nat.le_refl _), show skT mw xw p b sz c k (j + 1) = Found.Pnp740.skL _ k from rfl, nthP_skL _ k r hr]
  have es : segI sz (nthP (H (j + 1)) r).1 * sz = lowS mw xw p b sz c r (j + 1) := by
    rw [e']; rfl
  refine ⟨hn, Found.Pnp1804.src_true mw xw p b sz hsz hb c k j r n kk hr L hn (fun e he => ?_)⟩
  rw [<- Found.Pnp1805.rdc_true mw xw p b sz c k H d J G w C j r _ hr hall hw hc hH hT, <- es]
  exact hsrc e he

end Found.Pnp1806

#print axioms Found.Pnp1806.lo_true
#print axioms Found.Pnp1806.src_goal
