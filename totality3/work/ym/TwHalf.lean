/-
  ym/TwHalf — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 93): a kernel of an even number of steps is positive
  on every three points.
  W is the kernel of half the steps, V(x,y) = I_z(W(x,z) W(y,z)).
    ps3      **V is positive on every three points** (ym/TwAngl.Ps3): the form is the integral of (a W(x,z) + b W(y,z) + c W(w,z))²
    nn       V ≥ 0 when W ≥ 0
    ovl      hence the bound of ym/TwAngl for distant points without the hypothesis of positivity
  This removes one hypothesis of ym/TwAngl for abstract kernels of this form.  That the kernel of the box, with the integral of the chain, has this form is
  not proved here.  The overlap of neighbours stays a HYPOTHESIS.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwNear

namespace TwHalf

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwEven (Itg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A Z : Type} (I : (Z → R) → R) (hI : Itg K O Z I) (W : A → Z → R)

/-- the kernel of twice the steps -/
def V (x y : A) : R := I (fun z => K.mul (W x z) (W y z))

include hI in
theorem nn (W0 : ∀ x z, O.le K.zero (W x z)) (x y : A) : O.le K.zero (V K I W x y) :=
  TwRoad.inn K O hI _ (fun z => O.mul_nonneg _ _ (W0 x z) (W0 y z))

include hI in
/-- **positive on three points** -/
theorem ps3 (sqn : ∀ a : R, O.le K.zero (K.mul a a)) : TwAngl.Ps3 K O (V K I W) := fun x y w a b c => by
  have p := TwRoad.inn K O hI (fun z => K.mul (K.add (K.add (K.mul a (W x z)) (K.mul b (W y z))) (K.mul c (W w z)))
    (K.add (K.add (K.mul a (W x z)) (K.mul b (W y z))) (K.mul c (W w z)))) (fun z => sqn _)
  have e : ∀ z, K.mul (K.add (K.add (K.mul a (W x z)) (K.mul b (W y z))) (K.mul c (W w z))) (K.add (K.add (K.mul a (W x z)) (K.mul b (W y z))) (K.mul c (W w z))) =
      K.add (K.add (K.add (K.mul (K.mul a a) (K.mul (W x z) (W x z))) (K.mul (K.mul b b) (K.mul (W y z) (W y z)))) (K.mul (K.mul c c) (K.mul (W w z) (W w z))))
        (K.add (K.add (K.mul (K.mul (tw K) (K.mul a b)) (K.mul (W x z) (W y z))) (K.mul (K.mul (tw K) (K.mul b c)) (K.mul (W y z) (W w z))))
          (K.mul (K.mul (tw K) (K.mul a c)) (K.mul (W x z) (W w z)))) := fun z => by
    generalize W x z = p
    generalize W y z = q
    generalize W w z = r
    unfold tw
    lib_ring
  rw [TwHops.cg K O hI _ _ e] at p
  rw [hI.ad, hI.ad, hI.ad, hI.ad, hI.ad, hI.ml, hI.ml, hI.ml, hI.ml, hI.ml, hI.ml] at p
  refine O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_)
  unfold V
  generalize tw K = t
  lib_ring

include hI in
/-- **distant points, no hypothesis of positivity** -/
theorem ovl (sqn : ∀ a : R, O.le K.zero (K.mul a a)) (W0 : ∀ x z, O.le K.zero (W x z)) (u : A → R) (hu : ∀ x, K.mul (K.mul (u x) (u x)) (V K I W x x) = K.one)
    (u0 : ∀ x, O.le K.zero (u x)) (h1 : O.le K.zero K.one) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (p : Nat → A) (d : R) (r : Nat → R)
    (r0 : ∀ k, O.le K.zero (r k)) (hr : ∀ k, K.mul (r k) (cN K (k + 1)) = K.one)
    (h : ∀ j, O.le (K.mul (K.add K.one (K.neg d)) (K.mul (V K I W (p j) (p j)) (V K I W (p (j + 1)) (p (j + 1))))) (K.mul (V K I W (p j) (p (j + 1))) (V K I W (p j) (p (j + 1)))))
    (n : Nat) (hd : O.le (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d) K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d))) (K.add K.one (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d))))
        (K.mul (V K I W (p 0) (p 0)) (V K I W (p (n + 1)) (p (n + 1))))) (K.mul (V K I W (p 0) (p (n + 1))) (V K I W (p 0) (p (n + 1)))) :=
  TwAngl.ovl K O (V K I W) u (ps3 K O I hI W sqn) hu u0 (nn K O I hI W W0) h1 half h0 hh p d r r0 hr h n hd

end TwHalf
#print axioms TwHalf.nn
#print axioms TwHalf.ps3
#print axioms TwHalf.ovl
