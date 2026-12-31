/-
  ym/TwErrs — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 63): the errors of ym/TwFull.full for one mode and
  a slowly moving background.
  With the notations of ym/TwKind, X = ε² A² D the bound of U² E, Y = ε A³ D the bound of U³ E, a = l A² the bound of L U U'.
    r1b      r1 ≤ k₁ θ (1 + η) X + θ s (1 + λ) (4 T Y X + k₁ X²)
    z2b      z |e|² ≤ 3 X (1 + a) + (6 a (X + X) + Y X)/2
    dd       δ_1² + δ_2² ≤ (2 m)² when 0 ≤ δ_i and 3 (δ_1 + δ_2) ≤ 4 m
    err      **2 r1 + Q (δ_1² + δ_2²) + z |e|² ≤ the sum of these bounds**, with that of ym/TwKind.qd for the second term
  Each term of the bound has the factor ε, and after that either a further ε with A² D, or a power of A which is at least 4, with D ≤ 1 and ε ≤ 1.  So
  these are the kinds of errors of ym/TwThird; that last step is not made here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwKind

namespace TwErrs

open YMChain QBinom UVRec GaussLoss
open TwGroup (mul2)
open TwAng (sq3)
open TwCost (r1)
open TwFull (Vd z2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ml (c a b : R) (c0 : O.le K.zero c) (h : O.le a b) : O.le (K.mul c a) (K.mul c b) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ c0 (to_sub K O _ _ h)) (by lib_ring)

/-- the bound of ym/TwCost.r1 -/
def Br (F k κ1 θ η σ X Y : R) : R := K.add (K.mul (K.add (K.mul F k) κ1) (K.mul (K.mul θ (K.add K.one η)) X))
  (K.mul (K.mul θ σ) (K.add (K.mul F (K.mul Y X)) (K.mul (K.add (K.mul F k) κ1) (K.mul X X))))
/-- the bound of the shortfall -/
def Bz (hf a X Y : R) : R := K.add (K.mul (K.mul (K.add K.one (tw K)) X) (K.add K.one a))
  (K.mul hf (K.add (K.mul (K.mul (K.add K.one (tw K)) (tw K)) (K.mul a (K.add X X))) (K.mul Y X)))

theorem r1b (h1 : O.le K.zero K.one) (e1 e2 e3 η lam θ s U T k κ κ1 X Y : R) (T0 : O.le K.zero T) (k0 : O.le K.zero k) (κ0 : O.le K.zero κ) (hκ : O.le κ κ1) (th0 : O.le K.zero θ)
    (η0 : O.le K.zero η) (s0 : O.le K.zero s) (l0 : O.le K.zero lam) (U0 : O.le K.zero U)
    (hX : O.le (K.mul (K.mul U U) (sq3 K e1 e2 e3)) X) (hY : O.le (K.mul U (K.mul (K.mul U U) (sq3 K e1 e2 e3))) Y) :
    O.le (r1 K e1 e2 e3 η lam θ s U T k κ) (Br K (K.mul (fo K) T) k κ1 θ η (K.mul s (K.add K.one lam)) X Y) := by
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have F0 := O.mul_nonneg _ _ f0 T0
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O e1) (nn_add K O _ _ (TwistGap.sq0 K O e2) (TwistGap.sq0 K O e3))
  have x0 := O.mul_nonneg _ _ (TwistGap.sq0 K O U) E0
  have y0 := O.mul_nonneg _ _ U0 x0
  have B0 := nn_add K O _ _ (O.mul_nonneg _ _ F0 k0) (O.le_trans _ _ _ κ0 hκ)
  have t1 := O.mul_nonneg _ _ th0 (nn_add K O _ _ h1 η0)
  have t2 := O.mul_nonneg _ _ th0 (O.mul_nonneg _ _ s0 (nn_add K O _ _ h1 l0))
  have dk := to_sub K O _ _ hκ
  have xx := mul2 K O _ _ _ _ x0 x0 hX hX
  have yx := mul2 K O _ _ _ _ y0 x0 hY hX
  have c1 := nn_add K O _ _ (O.mul_nonneg _ _ dk (O.mul_nonneg _ _ t1 x0)) (O.mul_nonneg _ _ B0 (O.mul_nonneg _ _ t1 (to_sub K O _ _ hX)))
  have c2 := O.mul_nonneg _ _ t2 (nn_add K O _ _ (O.mul_nonneg _ _ F0 (to_sub K O _ _ yx)) (nn_add K O _ _ (O.mul_nonneg _ _ dk (O.mul_nonneg _ _ x0 x0)) (O.mul_nonneg _ _ B0 (to_sub K O _ _ xx))))
  refine of_cert K O _ _ _ (nn_add K O _ _ c1 c2) ?_
  unfold Br r1
  generalize K.mul (fo K) T = F
  generalize sq3 K e1 e2 e3 = E
  lib_ring

theorem z2b (h1 : O.le K.zero K.one) (U U' L hf E a X Y : R) (U0 : O.le K.zero U) (U0' : O.le K.zero U') (L0 : O.le K.zero L) (hf0 : O.le K.zero hf) (E0 : O.le K.zero E)
    (ha : O.le (K.mul L (K.mul U U')) a) (hX : O.le (K.mul (K.mul U U) E) X) (hW : O.le (K.mul (K.mul U U') E) X) (hX' : O.le (K.mul (K.mul U' U') E) X)
    (hY' : O.le (K.mul U' (K.mul (K.mul U' U') E)) Y) : O.le (K.mul (z2 K U U' L hf (K.mul (K.mul U U') E)) E) (Bz K hf a X Y) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have s0 := nn_add K O _ _ h1 t0
  have l0 := O.mul_nonneg _ _ L0 (O.mul_nonneg _ _ U0 U0')
  have x0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0) E0
  have w0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0 U0') E0
  have x0' := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0' U0') E0
  have p1 := mul2 K O _ _ _ _ x0 (nn_add K O _ _ h1 l0) hX (O.add_le_add _ _ _ _ (O.le_refl K.one) ha)
  have p2 := mul2 K O _ _ _ _ l0 (nn_add K O _ _ w0 x0') ha (O.add_le_add _ _ _ _ hW hX')
  have p3 := mul2 K O _ _ _ _ (O.mul_nonneg _ _ U0' x0') w0 hY' hW
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ s0 (to_sub K O _ _ p1))
    (O.mul_nonneg _ _ hf0 (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 t0) (to_sub K O _ _ p2)) (to_sub K O _ _ p3)))) ?_
  unfold Bz z2 Vd
  generalize tw K = t
  lib_ring

/-- **two losses** -/
theorem dd (h1 : O.le K.zero K.one) (T δ1 δ2 m : R) (T0 : O.le K.zero T) (hT : K.mul (K.add K.one (tw K)) T = K.one) (d1 : O.le K.zero δ1) (d2 : O.le K.zero δ2) (m0 : O.le K.zero m)
    (h : O.le (K.mul (K.add K.one (tw K)) (K.add δ1 δ2)) (K.mul (fo K) m)) : O.le (K.add (K.mul δ1 δ1) (K.mul δ2 δ2)) (K.mul (K.mul (tw K) m) (K.mul (tw K) m)) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have q := O.mul_nonneg _ _ T0 (nn_add K O _ _ (to_sub K O _ _ h) (O.mul_nonneg _ _ t0 m0))
  have e : K.mul T (K.add (K.add (K.mul (fo K) m) (K.neg (K.mul (K.add K.one (tw K)) (K.add δ1 δ2)))) (K.mul (tw K) m)) =
      K.mul (K.mul (K.add K.one (tw K)) T) (K.add (K.mul (tw K) m) (K.neg (K.add δ1 δ2))) := by
    unfold fo tw
    lib_ring
  rw [e, hT] at q
  have q' : O.le K.zero (K.add (K.mul (tw K) m) (K.neg (K.add δ1 δ2))) := O.le_trans _ _ _ q (R2aAbs.leq K O _ _ (K.one_mul _))
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ q' (nn_add K O _ _ (O.mul_nonneg _ _ t0 m0) (nn_add K O _ _ d1 d2))) (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ d1 d2))) ?_
  unfold tw
  lib_ring

/-- the bound of the terms of second order -/
def Bq (ε A D c : R) : R := K.mul ε (K.add (K.mul (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul (tw K) (tw K))) (K.mul ε (K.mul (K.mul (K.mul A (K.mul A A)) D) (K.mul (K.mul A (K.mul A A)) D))))
  (K.mul (K.mul (K.mul (K.add K.one (tw K)) (K.mul (tw K) (tw K))) c) (K.mul (K.mul (K.mul A (K.mul A A)) D) (K.mul (K.mul (K.mul A A) (K.mul A A)) D))))

/-- **the errors of one mode** -/
theorem err (h1 : O.le K.zero K.one) (e1 e2 e3 η lam θ s U U' u' g T k κ κ1 L l hf Λ ε A D c δ1 δ2 : R) (hl : K.mul Λ ε = K.one) (U0 : O.le K.zero U) (U0' : O.le K.zero U')
    (hU : O.le U (K.mul Λ A)) (hU' : O.le U' (K.mul Λ A)) (hE : TwKind.Slow K O ε D (sq3 K e1 e2 e3)) (T0 : O.le K.zero T) (hT : K.mul (K.add K.one (tw K)) T = K.one)
    (k0 : O.le K.zero k) (κ0 : O.le K.zero κ) (hκ : O.le κ κ1) (th0 : O.le K.zero θ) (η0 : O.le K.zero η) (s0 : O.le K.zero s) (l0 : O.le K.zero lam) (L0 : O.le K.zero L)
    (hL : O.le L (K.mul (K.mul ε ε) l)) (hf0 : O.le K.zero hf) (g0 : O.le K.zero g) (u0 : O.le K.zero u') (hu : O.le u' U') (c0 : O.le K.zero c) (hg : O.le (K.mul g u') c)
    (d1 : O.le K.zero δ1) (d2 : O.le K.zero δ2) (hd : O.le (K.mul (K.add K.one (tw K)) (K.add δ1 δ2)) (K.mul (fo K) (K.mul (K.mul U' U') (sq3 K e1 e2 e3)))) :
    O.le (K.add (K.add (K.mul (tw K) (r1 K e1 e2 e3 η lam θ s U T k κ))
        (K.mul (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul u' u')) (K.mul (K.add K.one (tw K)) (K.mul g (K.mul (K.mul u' u') (K.mul u' u'))))) (K.add (K.mul δ1 δ1) (K.mul δ2 δ2))))
        (K.mul (z2 K U U' L hf (K.mul (K.mul U U') (sq3 K e1 e2 e3))) (sq3 K e1 e2 e3)))
      (K.add (K.add (K.mul (tw K) (Br K (K.mul (fo K) T) k κ1 θ η (K.mul s (K.add K.one lam)) (K.mul (K.mul ε ε) (K.mul (K.mul A A) D)) (K.mul ε (K.mul (K.mul A (K.mul A A)) D)))) (Bq K ε A D c))
        (Bz K hf (K.mul l (K.mul A A)) (K.mul (K.mul ε ε) (K.mul (K.mul A A) D)) (K.mul ε (K.mul (K.mul A (K.mul A A)) D)))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have E0 : O.le K.zero (sq3 K e1 e2 e3) := nn_add K O _ _ (TwistGap.sq0 K O e1) (nn_add K O _ _ (TwistGap.sq0 K O e2) (TwistGap.sq0 K O e3))
  have x := TwKind.e2 K O Λ ε A D _ U U hl U0 U0 hU hU E0 hE
  have w := TwKind.e2 K O Λ ε A D _ U U' hl U0 U0' hU hU' E0 hE
  have x' := TwKind.e2 K O Λ ε A D _ U' U' hl U0' U0' hU' hU' E0 hE
  have y := TwKind.e3 K O Λ ε A D _ U hl U0 hU E0 hE
  have y' := TwKind.e3 K O Λ ε A D _ U' hl U0' hU' E0 hE
  have m0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ U0' U0') E0
  have s3 := nn_add K O _ _ h1 t0
  have Q0 : O.le K.zero (K.add (K.mul (K.mul (K.add K.one (tw K)) (K.add K.one (tw K))) (K.mul u' u')) (K.mul (K.add K.one (tw K)) (K.mul g (K.mul (K.mul u' u') (K.mul u' u'))))) :=
    nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ s3 s3) (O.mul_nonneg _ _ u0 u0)) (O.mul_nonneg _ _ s3 (O.mul_nonneg _ _ g0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (O.mul_nonneg _ _ u0 u0))))
  have a1 := ml K O _ _ _ t0 (r1b K O h1 e1 e2 e3 η lam θ s U T k κ κ1 _ _ T0 k0 κ0 hκ th0 η0 s0 l0 U0 x y)
  have a2 := O.le_trans _ _ _ (ml K O _ _ _ Q0 (dd K O h1 T δ1 δ2 _ T0 hT d1 d2 m0 hd)) (TwKind.qd K O Λ ε A D _ U' hl U0' hU' E0 hE h1 g u' c u0 hu c0 hg)
  have a3 := z2b K O h1 U U' L hf _ _ _ _ U0 U0' L0 hf0 E0 (TwKind.lu K O Λ ε A U U' hl U0 U0' hU hU' L l L0 hL) x w x' y'
  exact O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ a1 a2) a3

end TwErrs
#print axioms TwErrs.ml
#print axioms TwErrs.r1b
#print axioms TwErrs.z2b
#print axioms TwErrs.dd
#print axioms TwErrs.err
