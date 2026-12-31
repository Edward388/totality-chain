/-
  ym/TwSite — T45, CL1-b3 (Band, large boxes, step 47m-16f): **gain and cost of one site in the phases of a mode**.
  The gain (3/2) u' δ and the cost (4/3) u³ t² of two polarisations (ym/TwLead) are put into the form nt of ym/TwAng, which ym/TwGrow sums over
  the modes; everything is multiplied by 6 to have integers.  a are the numbers of the mode, e their change, u = 1/g the inverse rate,
  t the change of the inverse of 1 + g, P = (a·e)², E = |e|², X = |a|² E − P, q = (2 − ρ)².
    dbl      ((2 a + e)·e)² s ≤ 4 (s + s²) P + (1 + s) E²
    bal      q s (9 u' δ − 8 u³ t²) ≥ u⁵ (nt(α, β)(a) − 8 (1 + s) E²) with α = 9 q s κ, β = 32 (s + s²), when u' δ ≥ κ u⁵ X and q t² ≤ u² ((2 a + e)·e)²
    site     **the same with the bound of t² from ym/TwPhas**
    dpos     **2 α − β is positive**: 2 s ≤ 4 (2 α − β) when q ≥ 3, 4 κ ≥ 3 and 4 s ≤ 1
  So with the constants of the chain the gain outweighs the cost, the hypothesis D ≥ 0 of ym/TwGrow.grow; the term 8 (1 + s) E² is of higher order in the
  change of the background.  Not treated here: that the lowering δ of the chain is u⁴ X for the mode of a box (only u' δ ≥ κ u⁵ X is assumed), the
  replacement of the numbers a by the phases, the terms of higher order of ym/TwLead, and the sum along the chain.  So the sign of the running of the
  coupling is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPhas
import ym.TwOrb

namespace TwSite

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 3 -/
def th : R := K.add K.one (tw K)
/-- 8 -/
def ei : R := K.mul (tw K) (fo K)
/-- (2 − ρ)² -/
def qr (ρ : R) : R := K.mul (K.add (tw K) (K.neg ρ)) (K.add (tw K) (K.neg ρ))
/-- u⁵ -/
def u5 (u : R) : R := K.mul (K.mul u (K.mul u u)) (K.mul u u)
/-- the constant of the gain -/
def al (q s κ : R) : R := K.mul (K.mul (th K) (th K)) (K.mul (K.mul q s) κ)
/-- the constant of the cost -/
def be (s : R) : R := K.mul (K.mul (ei K) (fo K)) (K.add s (K.mul s s))

/-- **the change of the mass, with its first order apart** -/
theorem dbl (s a1 a2 a3 e1 e2 e3 : R) :
    O.le (K.mul s (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3)))
      (K.add (K.mul (K.mul (fo K) (K.add s (K.mul s s))) (ip K e1 e2 e3 a1 a2 a3)) (K.mul (K.add K.one s) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))) := by
  refine O.le_trans _ _ _ (TwAng.shf K e1 e2 e3 (K.mul (tw K) a1) (K.mul (tw K) a2) (K.mul (tw K) a3) O s e1 e2 e3) (R2aAbs.leq K O _ _ ?_)
  have e : ip K e1 e2 e3 (K.mul (tw K) a1) (K.mul (tw K) a2) (K.mul (tw K) a3) = K.mul (fo K) (ip K e1 e2 e3 a1 a2 a3) := by
    unfold ip fo tw
    lib_ring
  have f : ip K e1 e2 e3 e1 e2 e3 = K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3) := by
    unfold ip sq3
    lib_ring
  rw [e, f]
  generalize ip K e1 e2 e3 a1 a2 a3 = P
  generalize sq3 K e1 e2 e3 = E
  generalize fo K = c
  lib_ring

/-- **gain and cost** -/
theorem bal (h1 : O.le K.zero K.one) (u gd q s κ t2 a1 a2 a3 e1 e2 e3 : R) (u0 : O.le K.zero u) (q0 : O.le K.zero q) (s0 : O.le K.zero s)
    (hg : O.le (K.mul κ (K.mul (u5 K u) (K.add (K.mul (sq3 K a1 a2 a3) (sq3 K e1 e2 e3)) (K.neg (ip K e1 e2 e3 a1 a2 a3))))) gd)
    (ht : O.le (K.mul q t2) (K.mul (K.mul u u) (ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3)))) :
    O.le (K.mul (u5 K u) (K.add (nt K e1 e2 e3 (al K q s κ) (be K s) a1 a2 a3) (K.neg (K.mul (ei K) (K.mul (K.add K.one s) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))))))
      (K.mul (K.mul q s) (K.add (K.mul (K.mul (th K) (th K)) gd) (K.neg (K.mul (ei K) (K.mul (K.mul u (K.mul u u)) t2))))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have e0 : O.le K.zero (ei K) := O.mul_nonneg _ _ t0 f0
  have r0 : O.le K.zero (th K) := nn_add K O _ _ h1 t0
  have uu := O.mul_nonneg _ _ u0 u0
  have u3 := O.mul_nonneg _ _ u0 uu
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ r0 r0) (O.mul_nonneg _ _ q0 s0)) (to_sub K O _ _ hg)
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ e0 (O.mul_nonneg _ _ u3 s0)) (to_sub K O _ _ ht)
  have p3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ e0 (O.mul_nonneg _ _ u3 uu)) (to_sub K O _ _ (dbl K O s a1 a2 a3 e1 e2 e3))
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 (nn_add K O _ _ p2 p3)) ?_
  unfold nt al be u5
  generalize ip K e1 e2 e3 (K.add (K.mul (tw K) a1) e1) (K.add (K.mul (tw K) a2) e2) (K.add (K.mul (tw K) a3) e3) = Y
  generalize ip K e1 e2 e3 a1 a2 a3 = P
  generalize sq3 K e1 e2 e3 = E
  generalize sq3 K a1 a2 a3 = m
  generalize ei K = c8
  generalize fo K = c4
  generalize th K = c3
  lib_ring

/-- **gain and cost of one site in the phases** -/
theorem site (h1 : O.le K.zero K.one) (g g' h h' u gd ρ s κ a1 a2 a3 e1 e2 e3 : R) (gh : K.mul h (K.add K.one g) = K.one) (gh' : K.mul h' (K.add K.one g') = K.one)
    (hm : K.add (K.add K.one g) h = K.add (tw K) (sq3 K a1 a2 a3)) (hm' : K.add (K.add K.one g') h' = K.add (tw K) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)))
    (g0 : O.le K.zero g) (g0' : O.le K.zero g') (u0 : O.le K.zero u) (hu : K.mul u g = K.one) (r1 : O.le ρ K.one) (hr : O.le (K.mul (K.add K.one (K.neg ρ)) g) g')
    (s0 : O.le K.zero s) (hg : O.le (K.mul κ (K.mul (u5 K u) (K.add (K.mul (sq3 K a1 a2 a3) (sq3 K e1 e2 e3)) (K.neg (ip K e1 e2 e3 a1 a2 a3))))) gd) :
    O.le (K.mul (u5 K u) (K.add (nt K e1 e2 e3 (al K (qr K ρ) s κ) (be K s) a1 a2 a3) (K.neg (K.mul (ei K) (K.mul (K.add K.one s) (K.mul (sq3 K e1 e2 e3) (sq3 K e1 e2 e3)))))))
      (K.mul (K.mul (qr K ρ) s) (K.add (K.mul (K.mul (th K) (th K)) gd)
        (K.neg (K.mul (ei K) (K.mul (K.mul u (K.mul u u)) (K.mul (K.add h' (K.neg h)) (K.add h' (K.neg h)))))))) :=
  bal K O h1 u gd (qr K ρ) s κ _ a1 a2 a3 e1 e2 e3 u0 (TwistGap.sq0 K O _) s0 hg
    (TwPhas.site K O h1 g g' h h' u ρ a1 a2 a3 e1 e2 e3 gh gh' hm hm' g0 g0' hu r1 hr)

/-- **the gain outweighs the cost** -/
theorem dpos (h1 : O.le K.zero K.one) (q s κ : R) (hq : O.le (th K) q) (hk : O.le (th K) (K.mul (fo K) κ)) (s0 : O.le K.zero s) (hs : O.le (K.mul (fo K) s) K.one) :
    O.le (K.mul (tw K) s) (K.mul (fo K) (K.add (K.add (al K q s κ) (al K q s κ)) (K.neg (be K s)))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have r0 : O.le K.zero (th K) := nn_add K O _ _ h1 t0
  have m := TwGroup.mul2 K O _ _ _ _ r0 r0 hq hk
  have ts := O.mul_nonneg _ _ t0 s0
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ts (O.mul_nonneg _ _ r0 r0)) (to_sub K O _ _ m)
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ts (O.mul_nonneg _ _ f0 f0)) (to_sub K O _ _ hs)
  refine of_cert K O _ _ _ (nn_add K O _ _ p1 p2) ?_
  unfold al be ei th fo tw
  lib_ring

end TwSite
#print axioms TwSite.dbl
#print axioms TwSite.bal
#print axioms TwSite.site
#print axioms TwSite.dpos
