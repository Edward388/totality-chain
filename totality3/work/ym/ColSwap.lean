/-
  ym/ColSwap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17g): the exchange of ends with one path held at a fixed point.
  P(y,y',x) is the weight of the path x from y to y', and h(y,y') = Σ_x P(y,y',x).  Two closed paths, one from y to y and one from y₀ to y₀, are exchanged for two
  paths between y and y₀; y₀ is fixed, only y is summed.
    J3        the sum over y and over two paths
    ColMean   the exchange in the mean: J ≥ κ P(y,y,x) P(y₀,y₀,x') (1 + r), Σ J ≤ Σ P(y,y₀,x) P(y₀,y,x') + η, the mean of r is at least −d, and η ≤ κ ε Σ P P
    loss      **κ (1 − (d + ε)) h(y₀,y₀) Σ_y h(y,y) ≤ Σ_y h(y,y₀)²**
    col       **with 1 ≤ C κ (1 − (d + ε)): h(y₀,y₀) Σ_y h(y,y) ≤ C Σ_y h(y,y₀)²**, the inequality of ym/LowCol
  Compared with ym/FibSwap one of the two paths can be kept near the vacuum.  That ColMean holds for the slice with constants uniform in the box is not proved; Band0
  and T45 stay open.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FibSwap

namespace ColSwap

open YMChain UVRec GaussSum CellLoss PathShift PathMean TwoLoop GroupMv PairCube CubeMono SliceGp PushProd
open FibSwap (hh prd)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {X Y : Type} (w : Y → R) (ly : List Y) (u : X → R) (lx : List X)
  (w0 : ∀ y, O.le K.zero (w y)) (u0 : ∀ x, O.le K.zero (u x)) (P : Y → Y → X → R) (y0 : Y)

def J3 (f : Y → X → X → R) : R := I K w ly (fun y => I K u lx (fun x => I K u lx (fun x' => f y x x')))

include w0 u0 in
theorem j_mo (f g : Y → X → X → R) (h : ∀ y x x', O.le (f y x x') (g y x x')) : O.le (J3 K w ly u lx f) (J3 K w ly u lx g) :=
  I_mo K O w ly w0 _ _ (fun y => I_mo K O u lx u0 _ _ (fun x => I_mo K O u lx u0 _ _ (h y x)))

theorem j_ad (f g : Y → X → X → R) : J3 K w ly u lx (fun y x x' => K.add (f y x x') (g y x x')) = K.add (J3 K w ly u lx f) (J3 K w ly u lx g) := by
  unfold J3
  rw [← I_ad]
  refine I_cg K w ly _ _ (fun y => ?_)
  rw [← I_ad]
  refine I_cg K u lx _ _ (fun x => ?_)
  exact I_ad K u lx _ _

theorem j_c (c : R) (f : Y → X → X → R) : J3 K w ly u lx (fun y x x' => K.mul c (f y x x')) = K.mul c (J3 K w ly u lx f) := by
  unfold J3
  rw [← I_c]
  refine I_cg K w ly _ _ (fun y => ?_)
  rw [← I_c]
  refine I_cg K u lx _ _ (fun x => ?_)
  exact I_c K u lx c _

theorem tr : J3 K w ly u lx (fun y x x' => K.mul (P y y x) (P y0 y0 x')) = K.mul (I K w ly (fun y => hh K u lx P y y)) (hh K u lx P y0 y0) := by
  unfold J3
  refine Eq.trans (I_cg K w ly _ (fun y => K.mul (hh K u lx P y0 y0) (hh K u lx P y y)) (fun y => ?_)) ((I_c K w ly _ _).trans (K.mul_comm _ _))
  exact (prd K u lx (P y y) (P y0 y0)).trans (K.mul_comm _ _)

theorem sq (sh : ∀ y y', hh K u lx P y y' = hh K u lx P y' y) :
    J3 K w ly u lx (fun y x x' => K.mul (P y y0 x) (P y0 y x')) = I K w ly (fun y => K.mul (hh K u lx P y y0) (hh K u lx P y y0)) := by
  unfold J3
  refine I_cg K w ly _ _ (fun y => (prd K u lx (P y y0) (P y0 y)).trans ?_)
  exact congrArg (K.mul (hh K u lx P y y0)) (sh y0 y)

/-- **the exchange in the mean, one path at y₀ (open for the slice)** -/
def ColMean (κ d ε : R) : Prop :=
  ∃ (J r : Y → X → X → R) (η : R),
    (∀ y x x', O.le (K.mul κ (K.mul (K.mul (P y y x) (P y0 y0 x')) (K.add K.one (r y x x')))) (J y x x')) ∧
    O.le (J3 K w ly u lx J) (K.add (J3 K w ly u lx (fun y x x' => K.mul (P y y0 x) (P y0 y x'))) η) ∧
    O.le (K.mul (K.neg d) (J3 K w ly u lx (fun y x x' => K.mul (P y y x) (P y0 y0 x')))) (J3 K w ly u lx (fun y x x' => K.mul (K.mul (P y y x) (P y0 y0 x')) (r y x x'))) ∧
    O.le η (K.mul (K.mul κ ε) (J3 K w ly u lx (fun y x x' => K.mul (P y y x) (P y0 y0 x'))))

include w0 u0 in
/-- **the column from the mean of the exchange** -/
theorem loss (sh : ∀ y y', hh K u lx P y y' = hh K u lx P y' y) (κ d ε : R) (k0 : O.le K.zero κ) (H : ColMean K O w ly u lx P y0 κ d ε) :
    O.le (K.mul (K.mul κ (K.add K.one (K.neg (K.add d ε)))) (K.mul (I K w ly (fun y => hh K u lx P y y)) (hh K u lx P y0 y0)))
      (I K w ly (fun y => K.mul (hh K u lx P y y0) (hh K u lx P y y0))) := by
  obtain ⟨J, r, η, pt, a, mn, he⟩ := H
  have p := j_mo K O w ly u lx w0 u0 _ _ pt
  have e : J3 K w ly u lx (fun y x x' => K.mul κ (K.mul (K.mul (P y y x) (P y0 y0 x')) (K.add K.one (r y x x')))) =
      K.mul κ (K.add (J3 K w ly u lx (fun y x x' => K.mul (P y y x) (P y0 y0 x'))) (J3 K w ly u lx (fun y x x' => K.mul (K.mul (P y y x) (P y0 y0 x')) (r y x x')))) := by
    rw [← j_ad, ← j_c]
    unfold J3
    refine I_cg K w ly _ _ (fun y => I_cg K u lx _ _ (fun x => I_cg K u lx _ _ (fun x' => ?_)))
    show K.mul κ (K.mul (K.mul (P y y x) (P y0 y0 x')) (K.add K.one (r y x x'))) = K.mul κ (K.add (K.mul (P y y x) (P y0 y0 x')) (K.mul (K.mul (P y y x) (P y0 y0 x')) (r y x x')))
    generalize K.mul (P y y x) (P y0 y0 x') = b
    generalize r y x x' = c
    lib_ring
  rw [e] at p
  rw [← sq K w ly u lx P y0 sh, ← tr K w ly u lx P y0]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ p) (to_sub K O _ _ a)) (nn_add K O _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ mn)) (to_sub K O _ _ he))) ?_
  generalize J3 K w ly u lx (fun y x x' => K.mul (K.mul (P y y x) (P y0 y0 x')) (r y x x')) = z1
  generalize J3 K w ly u lx (fun y x x' => K.mul (P y y x) (P y0 y0 x')) = z2
  generalize J3 K w ly u lx (fun y x x' => K.mul (P y y0 x) (P y0 y x')) = z3
  generalize J3 K w ly u lx J = z4
  lib_ring

include w0 u0 in
/-- **the inequality for the column from y₀** -/
theorem col (sh : ∀ y y', hh K u lx P y y' = hh K u lx P y' y) (P0 : ∀ y y' x, O.le K.zero (P y y' x)) (κ d ε C : R) (k0 : O.le K.zero κ) (C0 : O.le K.zero C)
    (hC : O.le K.one (K.mul C (K.mul κ (K.add K.one (K.neg (K.add d ε)))))) (H : ColMean K O w ly u lx P y0 κ d ε) :
    O.le (K.mul (I K w ly (fun y => hh K u lx P y y)) (hh K u lx P y0 y0)) (K.mul C (I K w ly (fun y => K.mul (hh K u lx P y y0) (hh K u lx P y y0)))) := by
  have r := loss K O w ly u lx w0 u0 P y0 sh κ d ε k0 H
  have h0 : ∀ y y', O.le K.zero (hh K u lx P y y') := fun y y' => I_nn K O u lx u0 _ (P0 y y')
  have t0 := O.mul_nonneg _ _ (I_nn K O w ly w0 _ (fun y => h0 y y)) (h0 y0 y0)
  revert r t0
  generalize K.mul (I K w ly (fun y => hh K u lx P y y)) (hh K u lx P y0 y0) = T
  generalize I K w ly (fun y => K.mul (hh K u lx P y y0) (hh K u lx P y y0)) = D
  intro r t0
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ C0 (to_sub K O _ _ r)) (O.mul_nonneg _ _ (to_sub K O _ _ hC) t0)) ?_
  generalize K.mul κ (K.add K.one (K.neg (K.add d ε))) = z
  lib_ring

end ColSwap
#print axioms ColSwap.j_mo
#print axioms ColSwap.j_ad
#print axioms ColSwap.j_c
#print axioms ColSwap.tr
#print axioms ColSwap.sq
#print axioms ColSwap.loss
#print axioms ColSwap.col
