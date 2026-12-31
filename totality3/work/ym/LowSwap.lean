/-
  ym/LowSwap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-17a): the high modes are mixed, the low modes keep their own loss.
  A point is a pair (b, y), b the low modes and y the rest; h(b,y; b',y') ≥ 0 is the kernel, H(b,b') ≥ 0 a kernel of the low modes only, u(b,y) ≥ 0 a weight of the
  rest at given b, and s(b) = Σ_y u(b,y)².
    low    if u(b,y) u(b',y') H(b,b') ≤ h then Σ Σ s(b) s(b') H(b,b')² ≤ Σ Σ h²
    top    if h(b,y; b,y) ≤ C u(b,y)² H(b,b) + e(b,y) and Σ e ≤ δ t then t ≤ C Σ_b s(b) H(b,b) + δ t
    loss   **with the loss C' of the low modes, (Σ_b s(b) H(b,b))² ≤ C' Σ Σ s(b) s(b') H(b,b')², the whole loss is C² C'**: ((1 − δ) t)² ≤ C² C' Σ Σ h²
  In ym/FibCel.cells the number of the cells multiplies the loss; here nothing multiplies it but C², because the low modes are compared among each other through H.
  For the slice H would be the kernel of the long waves, whose loss is to come from the exchange of ym/FibSwap, and C the mixing of the short waves in the first
  and the last steps, as in ym/GoodAve.  Neither is proved here; SwapHol.SwHol, GoodAve.MeanG, Band0 and T45 stay open.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FibOne
import ym.FibLoss
import ym.CubeMono

namespace LowSwap

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop GroupMv PairCube CubeMono SliceGp PushProd

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {B Y : Type} (w : B → R) (l : List B) (w' : Y → R) (l' : List Y)
  (w0 : ∀ b, O.le K.zero (w b)) (w0' : ∀ y, O.le K.zero (w' y)) (h : B → Y → B → Y → R) (H : B → B → R) (u : B → Y → R)

/-- the weight of the rest at b -/
def s (b : B) : R := I K w' l' (fun y => K.mul (u b y) (u b y))
/-- the trace -/
def t : R := I K w l (fun b => I K w' l' (fun y => h b y b y))
/-- the sum of the squares -/
def D : R := I K w l (fun b => I K w l (fun b' => I K w' l' (fun y => I K w' l' (fun y' => K.mul (h b y b' y') (h b y b' y')))))
/-- the same for the low modes -/
def tH : R := I K w l (fun b => K.mul (s K w' l' u b) (H b b))
def dH : R := I K w l (fun b => I K w l (fun b' => K.mul (K.mul (s K w' l' u b) (s K w' l' u b')) (K.mul (H b b') (H b b'))))

variable (u0 : ∀ b y, O.le K.zero (u b y)) (H0 : ∀ b b', O.le K.zero (H b b'))

include w0 w0' u0 H0 in
theorem low (lw : ∀ b y b' y', O.le (K.mul (K.mul (u b y) (u b' y')) (H b b')) (h b y b' y')) : O.le (dH K w l w' l' H u) (D K w l w' l' h) := by
  refine I_mo K O w l w0 _ _ (fun b => I_mo K O w l w0 _ _ (fun b' => ?_))
  have e : K.mul (K.mul (s K w' l' u b) (s K w' l' u b')) (K.mul (H b b') (H b b')) =
      I K w' l' (fun y => I K w' l' (fun y' => K.mul (K.mul (K.mul (u b y) (u b' y')) (H b b')) (K.mul (K.mul (u b y) (u b' y')) (H b b')))) := by
    have a : ∀ y, I K w' l' (fun y' => K.mul (K.mul (K.mul (u b y) (u b' y')) (H b b')) (K.mul (K.mul (u b y) (u b' y')) (H b b'))) =
        K.mul (K.mul (s K w' l' u b') (K.mul (H b b') (H b b'))) (K.mul (u b y) (u b y)) := fun y => by
      refine Eq.trans (I_cg K w' l' _ (fun y' => K.mul (K.mul (K.mul (u b y) (u b y)) (K.mul (H b b') (H b b'))) (K.mul (u b' y') (u b' y'))) (fun y' => ?_)) ((I_c K w' l' _ _).trans ?_)
      · show K.mul (K.mul (K.mul (u b y) (u b' y')) (H b b')) (K.mul (K.mul (u b y) (u b' y')) (H b b')) = K.mul (K.mul (K.mul (u b y) (u b y)) (K.mul (H b b') (H b b'))) (K.mul (u b' y') (u b' y'))
        generalize u b y = p
        generalize u b' y' = r
        generalize H b b' = z
        lib_ring
      · show K.mul (K.mul (K.mul (u b y) (u b y)) (K.mul (H b b') (H b b'))) (s K w' l' u b') = _
        generalize s K w' l' u b' = p
        lib_ring
    rw [I_cg K w' l' _ _ a, I_c]
    show _ = K.mul (K.mul (s K w' l' u b') (K.mul (H b b') (H b b'))) (s K w' l' u b)
    generalize s K w' l' u b' = p
    generalize s K w' l' u b = r
    lib_ring
  rw [e]
  refine I_mo K O w' l' w0' _ _ (fun y => I_mo K O w' l' w0' _ _ (fun y' => ?_))
  have z := O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 b y) (u0 b' y')) (H0 b b')
  exact TwGroup.mul2 K O _ _ _ _ z z (lw b y b' y') (lw b y b' y')

include w0 w0' in
theorem top (C : R) (e : B → Y → R) (up : ∀ b y, O.le (h b y b y) (K.add (K.mul C (K.mul (K.mul (u b y) (u b y)) (H b b))) (e b y))) :
    O.le (t K w l w' l' h) (K.add (K.mul C (tH K w l w' l' H u)) (I K w l (fun b => I K w' l' (e b)))) := by
  refine O.le_trans _ _ _ (I_mo K O w l w0 _ _ (fun b => I_mo K O w' l' w0' _ _ (up b))) (R2aAbs.leq K O _ _ ?_)
  unfold tH
  rw [← I_c, ← I_ad]
  refine I_cg K w l _ _ (fun b => ?_)
  rw [I_ad, I_c]
  refine congrArg (fun z => K.add (K.mul C z) (I K w' l' (e b))) ?_
  refine Eq.trans (I_cg K w' l' _ (fun y => K.mul (H b b) (K.mul (u b y) (u b y))) (fun y => K.mul_comm _ _)) ((I_c K w' l' _ _).trans ?_)
  exact K.mul_comm _ _

include w0 w0' u0 H0 in
/-- **the losses of the low modes and of the rest** -/
theorem loss (C C' δ : R) (C0 : O.le K.zero C) (C0' : O.le K.zero C') (e : B → Y → R) (lw : ∀ b y b' y', O.le (K.mul (K.mul (u b y) (u b' y')) (H b b')) (h b y b' y'))
    (up : ∀ b y, O.le (h b y b y) (K.add (K.mul C (K.mul (K.mul (u b y) (u b y)) (H b b))) (e b y))) (he : O.le (I K w l (fun b => I K w' l' (e b))) (K.mul δ (t K w l w' l' h)))
    (hH : O.le (K.mul (tH K w l w' l' H u) (tH K w l w' l' H u)) (K.mul C' (dH K w l w' l' H u))) (t0 : O.le K.zero (K.mul (K.add K.one (K.neg δ)) (t K w l w' l' h))) :
    O.le (K.mul (K.mul (K.add K.one (K.neg δ)) (t K w l w' l' h)) (K.mul (K.add K.one (K.neg δ)) (t K w l w' l' h))) (K.mul (K.mul (K.mul C C) C') (D K w l w' l' h)) := by
  have a := top K O w l w' l' w0 w0' h H u C e up
  have d := low K O w l w' l' w0 w0' h H u u0 H0 lw
  have x : O.le (K.mul (K.add K.one (K.neg δ)) (t K w l w' l' h)) (K.mul C (tH K w l w' l' H u)) := of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ he)) (by lib_ring)
  have y := TwGroup.mul2 K O _ _ _ _ t0 t0 x x
  refine O.le_trans _ _ _ y (of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ C0 C0) (to_sub K O _ _ hH))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ C0 C0) C0') (to_sub K O _ _ d))) ?_)
  generalize tH K w l w' l' H u = p
  generalize dH K w l w' l' H u = r
  generalize D K w l w' l' h = z
  lib_ring

end LowSwap
#print axioms LowSwap.low
#print axioms LowSwap.top
#print axioms LowSwap.loss
