/-
  ym/FibMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47i): the condition on the fibres is needed only at values
  which carry the trace.
  f ≥ 0 is the trace of the block at x, H ≥ 0 the sum of the squares of the block between x and x', 0 ≤ β ≤ B a weight on pairs, 0 ≤ g ≤ 1
  the weight of the good values.
    main      **if β f f' ≤ c H when weighted by g g', the values with 1 − g carry at most δ of the trace, and
              m (Σ f)² ≤ Σ Σ β f f', then (m − 2 B δ) (Σ f)² ≤ c Σ Σ H**
    loss      the same for the blocks of a kernel on a product (ym/FibLoss)
  For the weight of ym/FarWeight B/m is a power of M, so δ must be small compared with a power of 1/M.  That the values of the holonomies
  which do not commute approximately carry so little of the trace is not proved here.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.BlockCS
import ym.FibLoss

namespace FibMean

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop GroupMv PairCube CubeMono SliceGp PushProd
open FibLoss (dg ov tr_e hs_e)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (w0 : ∀ x, O.le K.zero (w x))
variable (f g : A → R) (H β : A → A → R) (f0 : ∀ x, O.le K.zero (f x)) (g1 : ∀ x, O.le (g x) K.one)
  (B c m δ : R) (B0 : O.le K.zero B) (β0 : ∀ x y, O.le K.zero (β x y)) (βB : ∀ x y, O.le (β x y) B)

include w0 f0 g1 B0 β0 βB in
/-- **the values which carry little of the trace are dropped** -/
theorem main (h : ∀ x y, O.le (K.mul (K.mul (g x) (g y)) (K.mul (β x y) (K.mul (f x) (f y)))) (K.mul c (H x y)))
    (hd : O.le (I K w l (fun x => K.mul (K.add K.one (K.neg (g x))) (f x))) (K.mul δ (I K w l f)))
    (hm : O.le (K.mul m (K.mul (I K w l f) (I K w l f))) (I K w l (fun x => I K w l (fun y => K.mul (β x y) (K.mul (f x) (f y)))))) :
    O.le (K.mul (K.add m (K.neg (K.mul (K.add B B) δ))) (K.mul (I K w l f) (I K w l f))) (K.mul c (I K w l (fun x => I K w l (fun y => H x y)))) := by
  have F0 : O.le K.zero (I K w l f) := I_nn K O w l w0 f f0
  have p : ∀ x y, O.le (K.mul (β x y) (K.mul (f x) (f y)))
      (K.add (K.mul c (H x y)) (K.mul B (K.add (K.mul (K.mul (K.add K.one (K.neg (g x))) (f x)) (f y)) (K.mul (f x) (K.mul (K.add K.one (K.neg (g y))) (f y)))))) := fun x y => by
    have a := to_sub K O _ _ (h x y)
    have gx := to_sub K O _ _ (g1 x)
    have gy := to_sub K O _ _ (g1 y)
    have ff := O.mul_nonneg _ _ (f0 x) (f0 y)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (βB x y)) ff) (nn_add K O _ _ gx gy)
    have d := O.mul_nonneg _ _ (O.mul_nonneg _ _ (β0 x y) ff) (O.mul_nonneg _ _ gx gy)
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a b) d) ?_
    generalize β x y = b'
    generalize H x y = h'
    generalize f x = u
    generalize f y = u'
    generalize g x = v
    generalize g y = v'
    lib_ring
  have s := I_mo K O w l w0 _ _ (fun x => I_mo K O w l w0 _ _ (p x))
  have e : I K w l (fun x => I K w l (fun y => K.add (K.mul c (H x y)) (K.mul B (K.add (K.mul (K.mul (K.add K.one (K.neg (g x))) (f x)) (f y)) (K.mul (f x) (K.mul (K.add K.one (K.neg (g y))) (f y))))))) =
      K.add (K.mul c (I K w l (fun x => I K w l (fun y => H x y))))
        (K.mul B (K.add (K.mul (I K w l (fun x => K.mul (K.add K.one (K.neg (g x))) (f x))) (I K w l f)) (K.mul (I K w l f) (I K w l (fun x => K.mul (K.add K.one (K.neg (g x))) (f x)))))) := by
    rw [BlockCS.sq K w l, BlockCS.sq K w l, ← I_ad, ← I_c K w l B, ← I_c K w l c, ← I_ad]
    refine I_cg K w l _ _ (fun x => ?_)
    rw [← I_ad, ← I_c K w l B, ← I_c K w l c, ← I_ad]
  rw [e] at s
  have t := O.le_trans _ _ _ hm s
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn_add K O _ _ B0 B0) F0) (to_sub K O _ _ hd)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ t) q) ?_
  lib_ring

variable {A' : Type} (w' : A' → R) (l' : List A') (M : A × A' → A × A' → R) (w0' : ∀ y, O.le K.zero (w' y)) (M0 : ∀ p, O.le K.zero (M p p))

include w0 g1 B0 β0 βB w0' M0 in
/-- **the loss on the product** -/
theorem loss (h : ∀ x y, O.le (K.mul (K.mul (g x) (g y)) (K.mul (β x y) (K.mul (dg K w' l' M x) (dg K w' l' M y)))) (K.mul c (ov K w' l' M x y)))
    (hd : O.le (I K w l (fun x => K.mul (K.add K.one (K.neg (g x))) (dg K w' l' M x))) (K.mul δ (I K w l (dg K w' l' M))))
    (hm : O.le (K.mul m (K.mul (I K w l (dg K w' l' M)) (I K w l (dg K w' l' M)))) (I K w l (fun x => I K w l (fun y => K.mul (β x y) (K.mul (dg K w' l' M x) (dg K w' l' M y)))))) :
    O.le (K.mul (K.add m (K.neg (K.mul (K.add B B) δ))) (K.mul (I K (ww K w w') (px l' l) (fun p => M p p)) (I K (ww K w w') (px l' l) (fun p => M p p))))
      (K.mul c (I K (ww K w w') (px l' l) (fun p => I K (ww K w w') (px l' l) (fun q => K.mul (M p q) (M p q))))) := by
  rw [tr_e, hs_e]
  exact main K O w l w0 (dg K w' l' M) g (ov K w' l' M) β (fun x => I_nn K O w' l' w0' _ (fun y => M0 _)) g1 B c m δ B0 β0 βB h hd hm

end FibMean

#print axioms FibMean.main
#print axioms FibMean.loss
