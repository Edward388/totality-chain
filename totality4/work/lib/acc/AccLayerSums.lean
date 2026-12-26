/-
  lib/acc/AccLayerSums.lean — T46 shared library, P vs NP cell 5' (round 1059, depth-d layer sums).
  The three terms of AccScaleDT.scaleDT split by layer: total propagated reach of the upper layers <= WS, the sum over
  layers of (incoming small-reach bound lo of the layer below) x (layer wires) (reach_sum; fR, fR_le, split_at); big
  gates = per-layer big counts BCs (big_sum); band inputs <= per-layer band reach ES (e_sum; cX_or, band_reach).
    fR, WS, BCs, ES (definitions); fR_le, split_at, reach_sum, big_sum, cX_or, band_reach, e_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPreSize
namespace LibAccLayerSums
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le gsum_mul)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (orR gsum_split)
open LibAccDep3Scale (cX_orR cX_cond cX_le ind_or)
open LibAccFailD (rnext)
open LibAccFailDT (TLay tc bigT bandT EZ)
open LibAccScaleDT (GNT GFT GBT)
open LibAccPreSize (layer_reach prop_small)

/-- R of the first layer (0 if none). -/
def fR : List TLay → Nat
  | [] => 0
  | ((R, _, _), _, _) :: _ => R

/-- sum over layers of (incoming small reach bound) x (layer wires). -/
def WS (r lin : Nat) : List TLay → Nat
  | [] => 0
  | ((R, w, _), lo, _) :: L => lin * gsum (fun i => cX (Ns w i) R) (tc r L) + WS r lo L

theorem fR_le (r : Nat) : ∀ L : List TLay, fR L ≤ tc r L
  | [] => Nat.zero_le _
  | ((_, _, _), _, _) :: _ => Nat.le_refl _

theorem split_at (r : Nat) (L : List TLay) (f : Nat → Nat) (g : Nat → Nat) (A : Nat)
    (h1 : gsum f (tc r L) ≤ A) (h2 : gsum (fun i => f (tc r L + i)) (GNT r L) ≤ gsum g (GNT r L)) :
    gsum f (tc r L + GNT r L) ≤ A + gsum g (GNT r L) := by
  rw [gsum_split]; exact Nat.add_le_add h1 h2

/-- **Total propagated reach of the upper layers <= WS.** -/
theorem reach_sum (n r : Nat) : ∀ (L : List TLay) (Q : Nat → Nat → Bool) (lin : Nat),
    (∀ t, t < fR L → cX (Q t) n ≤ lin) → gsum (fun k => cX (GFT n r L Q k) n) (GNT r L) ≤ WS r lin L
  | [], _, _, _ => Nat.zero_le _
  | ((R, w, h), lo, hi) :: L, Q, lin, hQ => by
    show gsum (fun k => cX (GFT n r (((R, w, h), lo, hi) :: L) Q k) n) (tc r L + GNT r L) ≤ _
    have ih := reach_sum n r L
      (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j) lo
      (fun i hi' => prop_small n (tc r L) lo hi (rnext R w Q) i (Nat.lt_of_lt_of_le hi' (fR_le r L)))
    refine Nat.le_trans (split_at r L _ (fun k => cX (GFT n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j) k) n) (lin * gsum (fun i => cX (Ns w i) R) (tc r L)) ?_ (Nat.le_of_eq ?_)) (Nat.add_le_add_left ih _)
    · refine Nat.le_trans (Nat.le_of_eq (gsum_congr _ (fun i => cX (rnext R w Q i) n) _ (fun k hk => ?_))) ?_
      · show cX (cond (Nat.blt k (tc r L)) _ _) n = _
        rw [LibAccSignQ.blt_lt hk]; rfl
      · exact layer_reach n R (tc r L) lin w Q hQ
    · exact gsum_congr _ _ _ (fun i _ => by
        show cX (cond (Nat.blt (tc r L + i) (tc r L)) _ (GFT n r L _ (tc r L + i - tc r L))) n = _
        rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl)

/-- per-layer big counts. -/
def BCs (n r : Nat) : List TLay → (Nat → Nat → Bool) → Nat
  | [], _ => 0
  | ((R, w, _), lo, hi) :: L, Q =>
    cntS (bigT n hi (rnext R w Q)) (tc r L) +
      BCs n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j)

/-- per-layer band reach. -/
def ES (n r : Nat) : List TLay → (Nat → Nat → Bool) → Nat
  | [], _ => 0
  | ((R, w, _), lo, hi) :: L, Q =>
    gsum (fun i => cond (bandT n (tc r L) lo hi (rnext R w Q) i) (cX (rnext R w Q i) n) 0) (tc r L) +
      ES n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j)

theorem big_sum (n r : Nat) : ∀ (L : List TLay) (Q : Nat → Nat → Bool),
    gsum (fun k => ind (GBT n r L Q k)) (GNT r L) = BCs n r L Q
  | [], _ => LibAccHashAvg.gsum_zero _
  | ((R, w, h), lo, hi) :: L, Q => by
    show gsum (fun k => ind (GBT n r (((R, w, h), lo, hi) :: L) Q k)) (tc r L + GNT r L) = _
    rw [gsum_split]
    show _ = cntS _ (tc r L) + BCs n r L _
    rw [← big_sum n r L, cntS_eq]
    have a := gsum_congr (fun k => ind (GBT n r (((R, w, h), lo, hi) :: L) Q k)) (fun i => ind (bigT n hi (rnext R w Q) i))
      (tc r L) (fun k hk => by
        show ind (cond (Nat.blt k (tc r L)) _ _) = _
        rw [LibAccSignQ.blt_lt hk]; rfl)
    have b := gsum_congr (fun i => ind (GBT n r (((R, w, h), lo, hi) :: L) Q (tc r L + i)))
      (fun k => ind (GBT n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) &&
        rnext R w Q i j) k)) (GNT r L) (fun i _ => by
        show ind (cond (Nat.blt (tc r L + i) (tc r L)) _ (GBT n r L _ (tc r L + i - tc r L))) = _
        rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl)
    rw [a, b]

theorem cX_or (A B : Nat → Bool) (n : Nat) : cX (fun j => A j || B j) n ≤ cX A n + cX B n := by
  show gsum (fun j => ind (A j || B j)) n ≤ gsum (fun j => ind (A j)) n + gsum (fun j => ind (B j)) n
  rw [← gsum_add]
  exact gsum_le _ _ n (fun j _ => ind_or _ _)

theorem band_reach (n m lo hi : Nat) (pre : Nat → Nat → Bool) :
    cX (fun j => orR (fun i => bandT n m lo hi pre i && pre i j) m) n ≤
      gsum (fun i => cond (bandT n m lo hi pre i) (cX (pre i) n) 0) m :=
  Nat.le_trans (cX_orR (fun i j => bandT n m lo hi pre i && pre i j) n m)
    (gsum_le _ _ m (fun _ _ => Nat.le_of_eq (cX_cond _ _ n)))

theorem e_sum (n r : Nat) : ∀ (L : List TLay) (Q : Nat → Nat → Bool), cX (EZ n r L Q) n ≤ ES n r L Q
  | [], _ => Nat.le_of_eq (LibAccHashAvg.gsum_zero _)
  | ((R, w, _), lo, hi) :: L, Q =>
    Nat.le_trans (cX_or _ _ n) (Nat.add_le_add (band_reach n (tc r L) lo hi (rnext R w Q)) (e_sum n r L _))

end LibAccLayerSums

#print axioms LibAccLayerSums.fR_le
#print axioms LibAccLayerSums.split_at
#print axioms LibAccLayerSums.reach_sum
#print axioms LibAccLayerSums.big_sum
#print axioms LibAccLayerSums.cX_or
#print axioms LibAccLayerSums.band_reach
#print axioms LibAccLayerSums.e_sum
