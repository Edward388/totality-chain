/-
  ym/FibAve — T45, CL1-b3 (Band0, region of BandP, step 47m-10c): the loss of a fibre from one mean value.
  u W ≤ A ≤ G u W, A the kernel of the first and of the last steps, G ≥ 0 the ratio to a product.  g = c / (c + G) is a smooth cut-off.
    gm       the sum over the closed paths at y with the factor G(y,z) + G(y,z')
    cut      1 - g g' ≤ k (G + G') for k c = 1
    two      an inequality f ≤ g + k h of the terms passes to the double sums
    rest     so the closed paths which are dropped carry at most k gm
    ave      **if the mean of G(y,z) + G(y,z') over the closed paths is at most B, then FibTyp.Typ holds with the constant c and δ = k B**
    loss     **and ((1 - k B) t)² ≤ c⁴ Σ Σ h(y,y')²**: with c = 2 B the loss of the fibre is at most 64 B⁴
  For a product of modes the mean of G is the product of the means of the modes.  For the slice u, W, G with a bound B for all boxes are not given here (OPEN).
  Finite sums over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.FibTyp

namespace FibAve

open YMChain UVRec GaussSum CellLoss
open FibOne (mk3)
open FibTyp (At Typ)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {Y Z : Type} (l : List Z) (M : Z → Z → R) (A : Y → Z → R) (w : Y → R) (ly : List Y)

/-- the closed paths at y with the ratios at both times -/
def gm (G : Y → Z → R) (y : Y) : R :=
  sm K (fun z => sm K (fun z' => K.mul (K.mul (K.mul (A y z) (M z z')) (A y z')) (K.add (G y z) (G y z'))) l) l

theorem two (f g h : Z → Z → R) (k : R) (H : ∀ z z', O.le (f z z') (K.add (g z z') (K.mul k (h z z')))) :
    O.le (sm K (fun z => sm K (f z) l) l) (K.add (sm K (fun z => sm K (g z) l) l) (K.mul k (sm K (fun z => sm K (h z) l) l))) := by
  have a : ∀ z, O.le (sm K (f z) l) (K.add (sm K (g z) l) (K.mul k (sm K (h z) l))) := fun z => by
    refine O.le_trans _ _ _ (sm_mo K O (f z) (fun z' => K.add (g z z') (K.mul k (h z z'))) l (fun z' _ => H z z')) (R2aAbs.leq K O _ _ ?_)
    rw [← sm_sc K k (h z) l]
    exact sm_ad K (g z) (fun z' => K.mul k (h z z')) l
  refine O.le_trans _ _ _ (sm_mo K O (fun z => sm K (f z) l) (fun z => K.add (sm K (g z) l) (K.mul k (sm K (h z) l))) l (fun z _ => a z)) (R2aAbs.leq K O _ _ ?_)
  rw [← sm_sc K k (fun z => sm K (h z) l) l]
  exact sm_ad K (fun z => sm K (g z) l) (fun z => K.mul k (sm K (h z) l)) l

/-- the values of the cut-off: v is the inverse of c + G -/
theorem cut1 (c k G v : R) (k0 : O.le K.zero k) (hk : K.mul k c = K.one) (G0 : O.le K.zero G) (v0 : O.le K.zero v) (hv : K.mul v (K.add c G) = K.one) :
    O.le (K.add K.one (K.neg (K.mul c v))) (K.mul k G) ∧ O.le K.zero (K.add K.one (K.neg (K.mul c v))) := by
  have e : K.add K.one (K.neg (K.mul c v)) = K.mul v G := by
    rw [← hv]
    lib_ring
  have p := O.mul_nonneg _ _ v0 G0
  rw [e]
  refine ⟨of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 p) G0) ?_, p⟩
  have f : K.mul (K.mul k (K.mul v G)) G = K.add (K.mul (K.mul k G) (K.mul v (K.add c G))) (K.neg (K.mul (K.mul k c) (K.mul v G))) := by lib_ring
  rw [f, hv, hk]
  lib_ring

theorem cut (c k G G' v v' : R) (c0 : O.le K.zero c) (k0 : O.le K.zero k) (hk : K.mul k c = K.one) (G0 : O.le K.zero G) (G0' : O.le K.zero G') (v0 : O.le K.zero v) (v0' : O.le K.zero v')
    (hv : K.mul v (K.add c G) = K.one) (hv' : K.mul v' (K.add c G') = K.one) :
    O.le K.one (K.add (K.mul (K.mul c v) (K.mul c v')) (K.mul k (K.add G G'))) := by
  have a := cut1 K O c k G v k0 hk G0 v0 hv
  have b := cut1 K O c k G' v' k0 hk G0' v0' hv'
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ a.1) (to_sub K O _ _ b.1)) (O.mul_nonneg _ _ a.2 b.2)) ?_
  lib_ring

variable (M0 : ∀ z z', O.le K.zero (M z z')) (A0 : ∀ y z, O.le K.zero (A y z)) (G v : Y → Z → R) (G0 : ∀ y z, O.le K.zero (G y z)) (v0 : ∀ y z, O.le K.zero (v y z))
  (c k : R) (c0 : O.le K.zero c) (k0 : O.le K.zero k) (hk : K.mul k c = K.one) (hv : ∀ y z, K.mul (v y z) (K.add c (G y z)) = K.one)

include M0 A0 G0 v0 c0 k0 hk hv in
/-- **the paths which are dropped** -/
theorem rest (y : Y) : O.le (FibTyp.rest K l M A (fun y z => K.mul c (v y z)) y) (K.mul k (gm K l M A G y)) := by
  have a := two K O l (fun z z' => K.mul (K.mul (A y z) (M z z')) (A y z'))
    (fun z z' => K.mul (K.mul (At K A (fun y z => K.mul c (v y z)) y z) (M z z')) (At K A (fun y z => K.mul c (v y z)) y z'))
    (fun z z' => K.mul (K.mul (K.mul (A y z) (M z z')) (A y z')) (K.add (G y z) (G y z'))) k (fun z z' => by
      have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (A0 y z) (M0 z z')) (A0 y z'))
        (to_sub K O _ _ (cut K O c k (G y z) (G y z') (v y z) (v y z') c0 k0 hk (G0 y z) (G0 y z') (v0 y z) (v0 y z') (hv y z) (hv y z')))
      refine of_cert K O _ _ _ b ?_
      unfold At
      dsimp only
      generalize A y z = p
      generalize A y z' = p'
      generalize M z z' = m
      generalize G y z = r
      generalize G y z' = r'
      generalize v y z = s
      generalize v y z' = s'
      lib_ring)
  refine of_cert K O _ _ _ (to_sub K O _ _ a) ?_
  unfold FibTyp.rest mk3 gm
  generalize sm K (fun z => sm K (fun z' => K.mul (K.mul (A y z) (M z z')) (A y z')) l) l = x1
  generalize sm K (fun z => sm K (fun z' => K.mul (K.mul (At K A (fun y z => K.mul c (v y z)) y z) (M z z')) (At K A (fun y z => K.mul c (v y z)) y z')) l) l = x2
  generalize sm K (fun z => sm K (fun z' => K.mul (K.mul (K.mul (A y z) (M z z')) (A y z')) (K.add (G y z) (G y z'))) l) l = x3
  lib_ring

variable (u : Y → R) (W : Z → R) (u0 : ∀ y, O.le K.zero (u y)) (W0 : ∀ z, O.le K.zero (W z)) (w0 : ∀ y, O.le K.zero (w y))
  (lw : ∀ y z, O.le (K.mul (u y) (W z)) (A y z)) (uw : ∀ y z, O.le (A y z) (K.mul (G y z) (K.mul (u y) (W z)))) (B : R)
  (hB : O.le (sm K (fun y => K.mul (w y) (gm K l M A G y)) ly) (K.mul B (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly)))

include M0 A0 G0 v0 c0 k0 hk hv u0 W0 w0 lw uw hB in
/-- **a bound of the mean of the ratio is enough** -/
theorem ave : Typ K O l M A w ly c (K.mul k B) := by
  refine ⟨u, W, fun y z => K.mul c (v y z), ⟨u0, W0, fun y z => O.mul_nonneg _ _ c0 (v0 y z)⟩, lw, fun y z => ?_, ?_⟩
  · have z0 := O.mul_nonneg _ _ (u0 y) (W0 z)
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 (v0 y z)) (to_sub K O _ _ (uw y z))
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 c0) (v0 y z)) z0
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    have f : K.add (K.mul (K.mul c (v y z)) (K.add (K.mul (G y z) (K.mul (u y) (W z))) (K.neg (A y z)))) (K.mul (K.mul (K.mul c c) (v y z)) (K.mul (u y) (W z))) =
        K.add (K.mul (K.mul (v y z) (K.add c (G y z))) (K.mul c (K.mul (u y) (W z)))) (K.neg (K.mul (K.mul c (v y z)) (A y z))) := by
      generalize v y z = s
      generalize G y z = r
      generalize A y z = p
      generalize u y = q
      generalize W z = q'
      lib_ring
    rw [f, hv]
    dsimp only
    generalize v y z = s
    generalize A y z = p
    generalize u y = q
    generalize W z = q'
    lib_ring
  · refine O.le_trans _ _ _ (sm_mo K O (fun y => K.mul (w y) (FibTyp.rest K l M A (fun y z => K.mul c (v y z)) y)) (fun y => K.mul k (K.mul (w y) (gm K l M A G y))) ly (fun y _ =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 y) (to_sub K O _ _ (rest K O l M A M0 A0 G v G0 v0 c k c0 k0 hk hv y))) (by
        generalize FibTyp.rest K l M A (fun y z => K.mul c (v y z)) y = x1
        generalize gm K l M A G y = x2
        generalize w y = x3
        lib_ring))) ?_
    rw [sm_sc K k (fun y => K.mul (w y) (gm K l M A G y)) ly]
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ hB)) ?_
    generalize sm K (fun y => K.mul (w y) (gm K l M A G y)) ly = x1
    generalize sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly = x2
    lib_ring

include M0 A0 G0 v0 c0 k0 hk hv u0 W0 w0 lw uw hB in
/-- **the loss of the fibre from the mean of the ratio** -/
theorem loss (d1 : O.le (K.mul k B) K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg (K.mul k B))) (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly))
        (K.mul (K.add K.one (K.neg (K.mul k B))) (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly)))
      (K.mul (K.mul (K.mul c c) (K.mul c c)) (sm K (fun y => K.mul (w y) (sm K (fun y' => K.mul (w y') (K.mul (mk3 K l M (A y) (A y')) (mk3 K l M (A y) (A y')))) ly)) ly)) :=
  FibTyp.typ K O l M A w ly M0 w0 A0 c (K.mul k B) c0 d1 (ave K O l M A w ly M0 A0 G v G0 v0 c k c0 k0 hk hv u W u0 W0 w0 lw uw B hB)

end FibAve
#print axioms FibAve.two
#print axioms FibAve.cut1
#print axioms FibAve.cut
#print axioms FibAve.rest
#print axioms FibAve.ave
#print axioms FibAve.loss
