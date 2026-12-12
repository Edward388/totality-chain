/-
  ym/QuatTrace — T45, cycle 98 (node L3' for SU(2)): Re tr(g h†) = 2 g·h in quaternion coordinates.

  An SU(2) matrix is g = [[a + i b, c + i d], [−c + i d, a − i b]] with (a, b, c, d) a unit quaternion. Complex numbers
  are pairs over any commutative ring; re((x, y)(u, v)) = x u − y v.
    entry11, entry22   real parts of the diagonal entries of g h†
    retr_dot           Re tr(g h†) = 2 (a a' + b b' + c c' + d d')
  For unitary h, h⁻¹ = h†, so the crossing weight e^{(β/2) Re tr(g h⁻¹)} = e^{β g·h} is the power series of a Gram kernel
  (WilsonGram.wilson_rp with the four quaternion coordinates): reflection positivity of the SU(2) Wilson action, every
  truncation, with no citation besides N → ∞.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.WilsonGram

namespace QuatTrace

open YMChain

variable {R : Type} (K : DetChain.CRing R)

def cre (x y u v : R) : R := K.add (K.mul x u) (K.neg (K.mul y v))

theorem mul_neg_r (x y : R) : K.mul x (K.neg y) = K.neg (K.mul x y) := by
  rw [K.mul_comm, Signed.neg_mul' K, K.mul_comm]

/-- real part of (g h†)₁₁ -/
def entry11 (a b c d a' b' c' d' : R) : R := K.add (cre K a b a' (K.neg b')) (cre K c d c' (K.neg d'))

/-- real part of (g h†)₂₂ -/
def entry22 (a b c d a' b' c' d' : R) : R := K.add (cre K (K.neg c) d (K.neg c') (K.neg d')) (cre K a (K.neg b) a' b')

def dot (a b c d a' b' c' d' : R) : R := K.add (K.add (K.mul a a') (K.mul b b')) (K.add (K.mul c c') (K.mul d d'))

theorem e11 (a b c d a' b' c' d' : R) : entry11 K a b c d a' b' c' d' = dot K a b c d a' b' c' d' := by
  unfold entry11 cre dot
  rw [mul_neg_r, mul_neg_r, Signed.neg_neg' K, Signed.neg_neg' K]

theorem e22 (a b c d a' b' c' d' : R) : entry22 K a b c d a' b' c' d' = dot K a b c d a' b' c' d' := by
  unfold entry22 cre dot
  rw [CenterExp.neg_mul_neg, mul_neg_r, Signed.neg_neg' K, Signed.neg_mul', Signed.neg_neg' K, K.add_comm]

/-- **Re tr(g h†) = 2 g·h.** -/
theorem retr_dot (a b c d a' b' c' d' : R) :
    K.add (entry11 K a b c d a' b' c' d') (entry22 K a b c d a' b' c' d')
      = K.add (dot K a b c d a' b' c' d') (dot K a b c d a' b' c' d') := by
  rw [e11, e22]

end QuatTrace

#print axioms QuatTrace.retr_dot
