/-
  ym/SliceNbr — T45, CL1-b3 (Band0, step 47m-9b2, route d, part 99): from the comparison of neighbours in a ring with an exponential to the kernel of a time
  slice over the rationals.
  Hm is a map h from the rationals to an ordered commutative ring K which keeps sums, products and 1 and reflects the order.
    back     an inequality of the form of ym/TwRule.nbr for the images gives it for the rational numbers
    slice    **if h(k(x,y)) = I(w x y) for the kernel k of 2(m+1) steps and all neighbours on a path satisfy ym/TwRule.Nbr with one set of constants, then for
             every δ > 0 with s = 1 − δ − (n+1)² (d' + 2δ) ≥ 0: k(x_0,x_{n+1})² ≥ s² k(x_0,x_0) k(x_{n+1},x_{n+1})**
  So the chain from the bound of the means to the overlap of the kernel of the slice at distant configurations is closed.  Open are: Nbr for the box with
  constants for which (n+1)² d' is bounded below 1 for all boxes, and the formula h(k(x,y)) = I(w x y) with w near exponentials (the inner time slices
  written out as a finite rule); both are HYPOTHESES here.  Lean 4 core only, no axioms.
-/
import ym.SliceAng
import ym.TwRule

namespace SliceNbr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP SliceKer SliceTri
open SU2Char (cN)
open GaussLoss (tw)

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

/-- a map of the rationals which keeps the operations and reflects the order -/
structure Hm (h : Q → R) : Prop where
  ad : ∀ a b, h (ratR.add a b) = K.add (h a) (h b)
  ml : ∀ a b, h (ratR.mul a b) = K.mul (h a) (h b)
  ng : ∀ a, h (ratR.neg a) = K.neg (h a)
  on : h ratR.one = K.one
  re : ∀ a b, O.le (h a) (h b) → ratO.le a b

theorem back (h : Q → R) (H : Hm K O h) (d s t v : Q)
    (a : O.le (K.mul (K.add K.one (K.neg (h d))) (K.mul (h s) (h t))) (K.mul (h v) (h v))) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg d)) (ratR.mul s t)) (ratR.mul v v) := by
  apply H.re
  rw [H.ml, H.ad, H.on, H.ng, H.ml, H.ml]
  exact a

variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

include Ea E0 E1 En E2 in
/-- **the kernel of the slice at distant configurations, from neighbours** -/
theorem slice (h : Q → R) (H : Hm K O h) (S : Nat) (V : MP) (hV : Sy S V) (m : Nat) (k0 : ∀ x y : Pt S, ratO.le ratR.zero (Kr S (kp S V (m + m + 1)) x y))
    (kd : ∀ x : Pt S, YMChain.Pos ratR ratO (Kr S (kp S V (m + m + 1)) x x))
    {X : Type} {I : (X → R) → R} (hI : TwEven.Itg K O X I) (h1 : O.le K.zero K.one) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
    (w : Pt S → Pt S → X → R) (w0 : ∀ x y z, O.le K.zero (w x y z)) (sy : ∀ x y, I (w y x) = I (w x y))
    (hk : ∀ x y, h (Kr S (kp S V (m + m + 1)) x y) = I (w x y))
    (c d ε g : R) (c0 : O.le K.zero c) (g0 : O.le K.zero g) (hg : K.mul g (K.mul c c) = K.one) (d' : Q) (d0 : ratO.le ratR.zero d') (d1 : ratO.le d' ratR.one)
    (hd : O.le (K.add K.one (K.neg (h d'))) (K.mul g (K.add (K.add K.one (K.neg d)) (K.neg ε))))
    (p : Nat → Pt S) (hp : ∀ j, TwRule.Nbr K O E I half w (p j) (p (j + 1)) c d ε) (n : Nat) (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (hδ1 : ratO.le δ ratR.one) (s : Q)
    (hs : s = ratR.add (ratR.add ratR.one (ratR.neg δ)) (ratR.neg (ratR.mul (ratR.mul (cN ratR (n + 1)) (cN ratR (n + 1))) (ratR.add d' (ratR.add δ δ))))) (s0 : ratO.le ratR.zero s) :
    ratO.le (ratR.mul (ratR.mul s s) (ratR.mul (Kr S (kp S V (m + m + 1)) (p 0) (p 0)) (Kr S (kp S V (m + m + 1)) (p (n + 1)) (p (n + 1)))))
      (ratR.mul (Kr S (kp S V (m + m + 1)) (p 0) (p (n + 1))) (Kr S (kp S V (m + m + 1)) (p 0) (p (n + 1)))) := by
  refine SliceAng.ang S V hV m k0 kd p d' d0 d1 (fun j => ?_) n δ hδ hδ1 s hs s0
  refine back K O h H d' _ _ _ ?_
  rw [hk, hk, hk]
  exact TwRule.nbr K O E Ea E0 E1 En E2 I half w hI h1 h0 hh w0 sy (p j) (p (j + 1)) c d ε (h d') g c0 g0 hg hd (hp j)

end SliceNbr
#print axioms SliceNbr.back
#print axioms SliceNbr.slice
