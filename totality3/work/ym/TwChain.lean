/-
  ym/TwChain — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 12): the phases of a box turned off one
  direction after the other.
  W is the whole determinant of the box, z the sum of the squares of the phases in lattice units.  Read with one direction as the chain, W = f P
  with f the factor of the mode (0,0,0) and P the product over the other modes (ym/TwBox: P' ≤ P and a P ≤ b P' when the phase is turned off).
    Fc       z ≤ u f and f ≤ v z
    fc       u = 6 and v = 2 from ym/TwZero
    Cl       z W' ≤ c z' W and d z' W ≤ e z W': the quotients W/z and W'/z' agree up to constants
    step     **turning off the phase of the direction which is read as the chain gives Cl with c = u v, d = a, e = u v b**
    La       z N ≤ c W and a W ≤ b z N, N the product with all phases 0 and without the mode (0,0,0)
    last     the last phase gives La with c = u, b replaced by v b
    fin      Cl and then La give La, when the number z between them has an inverse ≥ 0; the constants multiply
    four     **three steps and the last one: W and z N agree up to constants**
  HYPOTHESES: the readings W = f P in each direction, with the bounds above, and the inverses of the sums z between the steps (so the phases which
  remain are not all 0).  That the readings of one box agree is ym/RingSwap for sides which are powers of two; it is not put in here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwZero

namespace TwChain

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- f is the factor of the lowest mode, z the sum of the squares of the phases -/
def Fc (u v z f : R) : Prop := O.le K.zero z ∧ O.le K.zero f ∧ O.le z (K.mul u f) ∧ O.le f (K.mul v z)

/-- W/z and W'/z' agree up to constants -/
def Cl (c d e z W z' W' : R) : Prop := O.le (K.mul z W') (K.mul c (K.mul z' W)) ∧ O.le (K.mul d (K.mul z' W)) (K.mul e (K.mul z W'))

/-- W and z N agree up to constants -/
def La (c a b z W N : R) : Prop := O.le (K.mul z N) (K.mul c W) ∧ O.le (K.mul a W) (K.mul b (K.mul z N))

/-- the bounds of ym/TwZero -/
theorem fc (h1 : O.le K.zero K.one) (z f : R) (z0 : O.le K.zero z) (f0 : O.le K.zero f) (l : O.le (K.mul (tw K) z) (K.mul (cN K 12) f))
    (h : O.le f (K.mul (tw K) z)) : Fc K O (cN K 6) (tw K) z f := by
  have e : cN K 12 = K.add (cN K 6) (cN K 6) := by
    show cN K (6 + 6) = _
    rw [SU2Char.cN_add]
  have t1 : O.le K.one (tw K) := of_cert K O _ _ _ h1 (by
    unfold tw
    lib_ring)
  refine ⟨z0, f0, TwistDet.can K O (tw K) _ _ t1 (O.le_trans _ _ _ l (R2aAbs.leq K O _ _ ?_)), h⟩
  rw [e]
  generalize cN K 6 = x
  unfold tw
  lib_ring

/-- **one phase turned off** -/
theorem step (u v z f P z' f' P' a b : R) (F : Fc K O u v z f) (F' : Fc K O u v z' f') (a0 : O.le K.zero a) (p0 : O.le K.zero P')
    (l : O.le P' P) (h : O.le (K.mul a P) (K.mul b P')) : Cl K O (K.mul u v) a (K.mul (K.mul u v) b) z (K.mul f P) z' (K.mul f' P') := by
  obtain ⟨z0, f0, zl, fl⟩ := F
  obtain ⟨z0', f0', zl', fl'⟩ := F'
  have q0 := O.le_trans _ _ _ p0 l
  have g := mul2 K O _ _ _ _ (O.mul_nonneg _ _ z0 f0') p0 (mul2 K O _ _ _ _ z0 f0' zl fl') l
  have g' := mul2 K O _ _ _ _ (O.mul_nonneg _ _ z0' f0) (O.mul_nonneg _ _ a0 q0) (mul2 K O _ _ _ _ z0' f0 zl' fl) h
  exact ⟨of_cert K O _ _ _ (to_sub K O _ _ g) (by lib_ring), of_cert K O _ _ _ (to_sub K O _ _ g') (by lib_ring)⟩

/-- **the last phase turned off** -/
theorem last (u v z f P N a b : R) (F : Fc K O u v z f) (a0 : O.le K.zero a) (n0 : O.le K.zero N) (l : O.le N P)
    (h : O.le (K.mul a P) (K.mul b N)) : La K O u a (K.mul v b) z (K.mul f P) N := by
  obtain ⟨z0, f0, zl, fl⟩ := F
  have g := mul2 K O _ _ _ _ z0 n0 zl l
  have g' := mul2 K O _ _ _ _ f0 (O.mul_nonneg _ _ a0 (O.le_trans _ _ _ n0 l)) fl h
  exact ⟨of_cert K O _ _ _ (to_sub K O _ _ g) (by lib_ring), of_cert K O _ _ _ (to_sub K O _ _ g') (by lib_ring)⟩

/-- a factor with an inverse is left out -/
theorem canc (z w x y : R) (e : K.mul z w = K.one) (w0 : O.le K.zero w) (h : O.le (K.mul z x) (K.mul z y)) : O.le x y := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ w0 (to_sub K O _ _ h)) ?_
  have k : K.mul w (K.add (K.mul z y) (K.neg (K.mul z x))) = K.mul (K.mul z w) (K.add y (K.neg x)) := by lib_ring
  rw [k, e, K.one_mul]

/-- **a step before the end** -/
theorem fin (c d e c' a b z W z' W' N w : R) (iv : K.mul z' w = K.one) (w0 : O.le K.zero w) (c0 : O.le K.zero c') (a0 : O.le K.zero a)
    (e0 : O.le K.zero e) (z0 : O.le K.zero z) (A : Cl K O c d e z W z' W') (B : La K O c' a b z' W' N) :
    La K O (K.mul c c') (K.mul d a) (K.mul e b) z W N := by
  obtain ⟨x, y⟩ := A
  obtain ⟨x', y'⟩ := B
  constructor
  · refine canc K O z' w _ _ iv w0 ?_
    exact of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ z0 (to_sub K O _ _ x')) (O.mul_nonneg _ _ c0 (to_sub K O _ _ x))) (by lib_ring)
  · refine canc K O z' w _ _ iv w0 ?_
    exact of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ y)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ e0 z0) (to_sub K O _ _ y'))) (by lib_ring)

/-- the box read with one direction as the chain, before and after its phase is turned off -/
def Rd (u v a b z W z' W' : R) : Prop := ∃ f P f' P', W = K.mul f P ∧ W' = K.mul f' P' ∧ Fc K O u v z f ∧ Fc K O u v z' f' ∧
  O.le K.zero P' ∧ O.le P' P ∧ O.le (K.mul a P) (K.mul b P')

theorem rd_cl (u v a b z W z' W' : R) (a0 : O.le K.zero a) (h : Rd K O u v a b z W z' W') :
    Cl K O (K.mul u v) a (K.mul (K.mul u v) b) z W z' W' := by
  obtain ⟨f, P, f', P', e, e', F, F', p0, l, k⟩ := h
  rw [e, e']
  exact step K O u v z f P z' f' P' a b F F' a0 p0 l k

/-- **all four phases turned off** -/
theorem four (u v a b : R) (u0 : O.le K.zero u) (v0 : O.le K.zero v) (a0 : O.le K.zero a) (b0 : O.le K.zero b)
    (z1 W1 z2 W2 z3 W3 z4 f4 P4 N w2 w3 w4 : R) (z10 : O.le K.zero z1) (z20 : O.le K.zero z2) (z30 : O.le K.zero z3)
    (i2 : K.mul z2 w2 = K.one) (i3 : K.mul z3 w3 = K.one) (i4 : K.mul z4 w4 = K.one)
    (w20 : O.le K.zero w2) (w30 : O.le K.zero w3) (w40 : O.le K.zero w4)
    (h1 : Rd K O u v a b z1 W1 z2 W2) (h2 : Rd K O u v a b z2 W2 z3 W3) (h3 : Rd K O u v a b z3 W3 z4 (K.mul f4 P4))
    (F : Fc K O u v z4 f4) (n0 : O.le K.zero N) (l : O.le N P4) (h : O.le (K.mul a P4) (K.mul b N)) :
    La K O (K.mul (K.mul u v) (K.mul (K.mul u v) (K.mul (K.mul u v) u))) (K.mul a (K.mul a (K.mul a a)))
      (K.mul (K.mul (K.mul u v) b) (K.mul (K.mul (K.mul u v) b) (K.mul (K.mul (K.mul u v) b) (K.mul v b)))) z1 W1 N := by
  have c0 := O.mul_nonneg _ _ u0 v0
  have e0 := O.mul_nonneg _ _ c0 b0
  have s4 := last K O u v z4 f4 P4 N a b F a0 n0 l h
  have s3 := fin K O _ _ _ _ _ _ _ _ _ _ _ w4 i4 w40 u0 a0 e0 z30 (rd_cl K O _ _ _ _ _ _ _ _ a0 h3) s4
  have s2 := fin K O _ _ _ _ _ _ _ _ _ _ _ w3 i3 w30 (O.mul_nonneg _ _ c0 u0) (O.mul_nonneg _ _ a0 a0) e0 z20 (rd_cl K O _ _ _ _ _ _ _ _ a0 h2) s3
  exact fin K O _ _ _ _ _ _ _ _ _ _ _ w2 i2 w20 (O.mul_nonneg _ _ c0 (O.mul_nonneg _ _ c0 u0)) (O.mul_nonneg _ _ a0 (O.mul_nonneg _ _ a0 a0)) e0 z10
    (rd_cl K O _ _ _ _ _ _ _ _ a0 h1) s2

end TwChain
#print axioms TwChain.fc
#print axioms TwChain.step
#print axioms TwChain.last
#print axioms TwChain.canc
#print axioms TwChain.fin
#print axioms TwChain.rd_cl
#print axioms TwChain.four
