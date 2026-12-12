/-
  ym/VGPd — T45, G56e-4b5f (a), pair route (step e8b-L2, delta form): the lower-bound pattern that keeps the large
  cancellation of gP.  Write z = z_lo + p, y = y_lo + q (0 ≤ p ≤ P, 0 ≤ q ≤ Q) and expand exactly:
      G = Q₀ + sD(p, q; pos) − sD(p, q; neg),
  where sD sums monomials cN c · A^a X^b x^e p^i q^l with nonnegative atoms.  Then
      Q₀ − sD(P, Q; neg) ≤ G      (the positive delta terms are dropped, the negative ones are pushed to the widths).
  The δ⁰ part Q₀ is exact, so the cancellation inside it is kept (numerically the bound is ≥ 0.9995·gP uniformly as
  a·x → 0, where the coefficientwise split of VGPbonf/VGPy fails).
  Lemmas: sD_nn, sD_mono, le_add_nn, low_delta.  Lean 4 core only, no axioms.
-/
import ym.VGPy

namespace VGPd

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Σ cN c · A^a · X^b · x^e · p^i · q^l over a list of (c, a, b, e, i, l) -/
def sD (A X x p q : R) : List (Nat × Nat × Nat × Nat × Nat × Nat) → R
  | [] => K.zero
  | t :: r => K.add (K.mul (K.mul (K.mul (K.mul (K.mul (cN K t.1) (LibRing.pw K A t.2.1)) (LibRing.pw K X t.2.2.1))
      (LibRing.pw K x t.2.2.2.1)) (LibRing.pw K p t.2.2.2.2.1)) (LibRing.pw K q t.2.2.2.2.2)) (sD A X x p q r)

theorem sD_nn (h1 : O.le K.zero K.one) (A X x p q : R) (hA : O.le K.zero A) (hX : O.le K.zero X)
    (hx : O.le K.zero x) (hp : O.le K.zero p) (hq : O.le K.zero q) : ∀ L, O.le K.zero (sD K A X x p q L)
  | [] => O.le_refl _
  | t :: r => by
    have m1 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 t.1) (PolyBox.pw_nn K O h1 A hA t.2.1)
    have m2 := O.mul_nonneg _ _ m1 (PolyBox.pw_nn K O h1 X hX t.2.2.1)
    have m3 := O.mul_nonneg _ _ m2 (PolyBox.pw_nn K O h1 x hx t.2.2.2.1)
    have m4 := O.mul_nonneg _ _ m3 (PolyBox.pw_nn K O h1 p hp t.2.2.2.2.1)
    have m5 := O.mul_nonneg _ _ m4 (PolyBox.pw_nn K O h1 q hq t.2.2.2.2.2)
    have s := O.add_le_add _ _ _ _ m5 (sD_nn h1 A X x p q hA hX hx hp hq r)
    rw [K.zero_add] at s
    exact s

theorem sD_mono (h1 : O.le K.zero K.one) (A X x p q p' q' : R) (hA : O.le K.zero A) (hX : O.le K.zero X)
    (hx : O.le K.zero x) (hp : O.le K.zero p) (hq : O.le K.zero q) (hpp : O.le p p') (hqq : O.le q q') :
    ∀ L, O.le (sD K A X x p q L) (sD K A X x p' q' L)
  | [] => O.le_refl _
  | t :: r => by
    have hp' : O.le K.zero p' := O.le_trans _ _ _ hp hpp
    have m1 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 t.1) (PolyBox.pw_nn K O h1 A hA t.2.1)
    have m2 := O.mul_nonneg _ _ m1 (PolyBox.pw_nn K O h1 X hX t.2.2.1)
    have m3 := O.mul_nonneg _ _ m2 (PolyBox.pw_nn K O h1 x hx t.2.2.2.1)
    have a1 := VGPy.mul_le_mul_left' K O _ _ _ m3 (VGPy.pw_mono K O h1 p p' hp hpp t.2.2.2.2.1)
    have a2 := O.mul_le_mul_right _ _ _ a1 (PolyBox.pw_nn K O h1 q hq t.2.2.2.2.2)
    have m4 := O.mul_nonneg _ _ m3 (PolyBox.pw_nn K O h1 p' hp' t.2.2.2.2.1)
    have a3 := VGPy.mul_le_mul_left' K O _ _ _ m4 (VGPy.pw_mono K O h1 q q' hq hqq t.2.2.2.2.2)
    exact O.add_le_add _ _ _ _ (O.le_trans _ _ _ a2 a3) (sD_mono h1 A X x p q p' q' hA hX hx hp hq hpp hqq r)

theorem le_add_nn (a b : R) (hb : O.le K.zero b) : O.le a (K.add a b) := by
  have s := O.add_le_add _ _ _ _ (O.le_refl a) hb
  rw [DetChain.add_zero'] at s
  exact s

/-- **delta-form lower bound** -/
theorem low_delta (h1 : O.le K.zero K.one) (A X x p q P Q Q0 G : R) (Lp Ln : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (hA : O.le K.zero A) (hX : O.le K.zero X) (hx : O.le K.zero x) (hp : O.le K.zero p) (hq : O.le K.zero q)
    (hpP : O.le p P) (hqQ : O.le q Q)
    (hG : G = K.add (K.add Q0 (sD K A X x p q Lp)) (K.neg (sD K A X x p q Ln))) :
    O.le (K.add Q0 (K.neg (sD K A X x P Q Ln))) G := by
  rw [hG]
  have e1 := le_add_nn K O Q0 _ (sD_nn K O h1 A X x p q hA hX hx hp hq Lp)
  have e2 := RingDMono.neg_le_neg K O _ _ (sD_mono K O h1 A X x p q P Q hA hX hx hp hq hpP hqQ Ln)
  exact O.add_le_add _ _ _ _ e1 e2

end VGPd

#print axioms VGPd.sD_nn
#print axioms VGPd.sD_mono
#print axioms VGPd.le_add_nn
#print axioms VGPd.low_delta
