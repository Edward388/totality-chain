/-
  ym/TwPhase — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 57): the net gain of one polarisation, with the
  cost of the phases.
  n, n' are the directions of the chords at two times, f a unit vector across n, f' = S f the carried one (ym/TwFrame), across n', x = (f·n')², and C the
  cosines of the changes of the half phases, 0 ≤ 1 − C ≤ ζ.
    wd1      with C = 1 the sum of ym/TwReal is the inner product
    net      **4 (Σ C n f')² + (Σ C f f')² ≥ 1 + (4 − 2 q) x − 10 ζ**
  The first term is the lowering of the diagonal by ym/TwReal.low with the weight U², n = U a, the second the square of the link by ym/TwReal.ovl.  So the
  lowering minus the loss of the link is at least (4 − 2 q) x − 10 ζ; the constant 10 ζ is taken out of the chain in ym/TwShift.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwHerm

namespace TwPhase

open YMChain QBinom UVRec GaussLoss
open TwFrame (dot S)
open TwReal (wd)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem wd1 (f g : R × R × R) : wd K K.one K.one K.one f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2 = dot K f g := by
  unfold wd dot
  lib_ring

/-- the weighted inner product -/
def wv (C f g : R × R × R) : R := wd K C.1 C.2.1 C.2.2 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2

/-- the cosines are near one -/
def Nc (C : R × R × R) (ζ : R) : Prop := (O.le K.zero (K.add K.one (K.neg C.1)) ∧ O.le (K.add K.one (K.neg C.1)) ζ) ∧
  (O.le K.zero (K.add K.one (K.neg C.2.1)) ∧ O.le (K.add K.one (K.neg C.2.1)) ζ) ∧ (O.le K.zero (K.add K.one (K.neg C.2.2)) ∧ O.le (K.add K.one (K.neg C.2.2)) ζ)

theorem lss (h1 : O.le K.zero K.one) (C f g : R × R × R) (ζ : R) (hC : Nc K O C ζ) (nf : dot K f f = K.one) (ng : dot K g g = K.one) :
    O.le (K.add (K.mul (dot K f g) (dot K f g)) (K.neg (K.mul (tw K) ζ))) (K.mul (wv K C f g) (wv K C f g)) := by
  have p := TwReal.loss K O C.1 C.2.1 C.2.2 h1 f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2 ζ nf ng hC.1.1 hC.2.1.1 hC.2.2.1 hC.1.2 hC.2.1.2 hC.2.2.2
  rw [wd1] at p
  exact p

/-- **the net gain of one polarisation** -/
theorem net (h1 : O.le K.zero K.one) (n n' f C : R × R × R) (q ζ : R) (n1 : dot K n n = K.one) (n1' : dot K n' n' = K.one) (hq : K.mul q (K.add K.one (dot K n n')) = K.one)
    (f1 : dot K f f = K.one) (hf : dot K f n = K.zero) (hC : Nc K O C ζ) :
    O.le (K.add (K.add K.one (K.mul (K.add (fo K) (K.neg (K.mul (tw K) q))) (K.mul (dot K f n') (dot K f n')))) (K.neg (K.add (K.mul (fo K) (K.mul (tw K) ζ)) (K.mul (tw K) ζ))))
      (K.add (K.mul (fo K) (K.mul (wv K C n (S K n n' q f)) (wv K C n (S K n n' q f)))) (K.mul (wv K C f (S K n n' q f)) (wv K C f (S K n n' q f)))) := by
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have g1 : dot K (S K n n' q f) (S K n n' q f) = K.one := by rw [TwFrame.pres K n n' q n1 n1' hq, f1]
  have a := lss K O h1 C n (S K n n' q f) ζ hC n1 g1
  have b := lss K O h1 C f (S K n n' q f) ζ hC f1 g1
  rw [TwFrame.dc K n (S K n n' q f), TwFrame.Sn K n n' q n1 hq] at a
  rw [TwFrame.ov K n n' q f hf, f1] at b
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ f0 (to_sub K O _ _ a)) (to_sub K O _ _ b)) (TwistGap.sq0 K O (K.mul q (K.mul (dot K f n') (dot K f n'))))) ?_
  generalize wv K C n (S K n n' q f) = y
  generalize wv K C f (S K n n' q f) = z
  generalize dot K f n' = x
  generalize fo K = c
  unfold tw
  lib_ring

end TwPhase
#print axioms TwPhase.wd1
#print axioms TwPhase.lss
#print axioms TwPhase.net
