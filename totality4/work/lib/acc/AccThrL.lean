/-
  lib/acc/AccThrL.lean — T46 shared library, P vs NP cell 5' (round 1064, thresholds chosen layer by layer).
  thr builds the threshold list of a depth-d circuit from the bottom: a layer with j layers above it, whose lower
  threshold is x, uses the ladder lad (Gf j) x (c x) and takes the first light band of its own propagated reach
  (bandE, reachS, kch; decidable search, no choice); the reach then propagates through its small gates. The layers are
  kept (tl_thr, tc_thr; tcL), the chosen band is light, (c x)(band reach) <= layer reach (kch_ok), and the chosen hi is
  Gf j of the chosen lo (hi_eq).
    tcL, bandE, reachS, kch, thr (definitions); tl_thr, tc_thr, kch_ok, hi_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLadPick
import lib.acc.AccDepDBand
namespace LibAccThrL
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccHashAvg (cX)
open LibAccFailD (rnext)
open LibAccFailDT (TLay tl tc bigT bandT)
open LibAccLadPick (lad fl fl_ok lad_step lad_ge lad_top lad_dec iterG)

/-- gate count of the first layer's lower layer on a plain layer list (r at the top). -/
def tcL (r : Nat) : List Lay → Nat
  | [] => r
  | (R, _, _) :: _ => R

/-- band reach of band k (bands of the ladder D). -/
def bandE (n m : Nat) (pre : Nat → Nat → Bool) (D : Nat → Nat) (k : Nat) : Nat :=
  gsum (fun i => cond (bandT n m (D (k + 1)) (D k) pre i) (cX (pre i) n) 0) m

/-- total reach of the first m gates. -/
def reachS (n m : Nat) (pre : Nat → Nat → Bool) : Nat := gsum (fun i => cX (pre i) n) m

/-- the chosen band: first light band among M = c x bands of the ladder lad G x M. -/
def kch (n m c x : Nat) (G : Nat → Nat) (pre : Nat → Nat → Bool) : Nat :=
  fl (bandE n m pre (lad G x (c * x))) (c * x) (reachS n m pre) (c * x)

/-- **Thresholds chosen layer by layer from the bottom.** Gf j is the ladder step for a layer with j layers above it;
    the lower threshold x of the layer below starts the ladder; reach propagates through small gates. -/
def thr (n r c : Nat) (Gf : Nat → Nat → Nat) : List Lay → (Nat → Nat → Bool) → Nat → List TLay
  | [], _, _ => []
  | (R, w, h) :: Ls, Q, x =>
    ((R, w, h), lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) + 1),
      lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q))) ::
    thr n r c Gf Ls (fun i j => !(bigT n (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q)))
        (rnext R w Q) i ||
      bandT n (tcL r Ls) (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) + 1))
        (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q))) (rnext R w Q) i) &&
      rnext R w Q i j)
      (lad (Gf Ls.length) x (c * x) (kch n (tcL r Ls) c x (Gf Ls.length) (rnext R w Q) + 1))

theorem tl_thr (n r c : Nat) (Gf : Nat → Nat → Nat) : ∀ (Ls : List Lay) (Q : Nat → Nat → Bool) (x : Nat),
    tl (thr n r c Gf Ls Q x) = Ls
  | [], _, _ => rfl
  | (R, w, h) :: Ls, Q, x => by
    show (R, w, h) :: tl (thr n r c Gf Ls _ _) = (R, w, h) :: Ls
    rw [tl_thr n r c Gf Ls]

theorem tc_thr (n r c : Nat) (Gf : Nat → Nat → Nat) : ∀ (Ls : List Lay) (Q : Nat → Nat → Bool) (x : Nat),
    tc r (thr n r c Gf Ls Q x) = tcL r Ls
  | [], _, _ => rfl
  | (_, _, _) :: _, _, _ => rfl

/-- **The chosen band is light and inside the ladder** (when x >= 1, c >= 1). -/
theorem kch_ok (n m c x : Nat) (G : Nat → Nat) (pre : Nat → Nat → Bool) (hG : ∀ y, y ≤ G y)
    (hc : 0 < c) (hx : 0 < x) :
    kch n m c x G pre < c * x ∧ (c * x) * bandE n m pre (lad G x (c * x)) (kch n m c x G pre) ≤ reachS n m pre :=
  fl_ok _ _ (c * x) (Nat.mul_pos hc hx) (LibAccBandLayer.bandT_sum n m pre (lad G x (c * x)) (lad_dec G hG x (c * x)) (c * x))

/-- the chosen hi is G of the chosen lo. -/
theorem hi_eq (n m c x : Nat) (G : Nat → Nat) (pre : Nat → Nat → Bool) (hG : ∀ y, y ≤ G y) (hc : 0 < c) (hx : 0 < x) :
    lad G x (c * x) (kch n m c x G pre) = G (lad G x (c * x) (kch n m c x G pre + 1)) :=
  lad_step G x (c * x) _ (kch_ok n m c x G pre hG hc hx).1

end LibAccThrL

#print axioms LibAccThrL.tl_thr
#print axioms LibAccThrL.tc_thr
#print axioms LibAccThrL.kch_ok
#print axioms LibAccThrL.hi_eq
