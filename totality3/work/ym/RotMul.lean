/-
  ym/RotMul — T45, CL1-b3 (Band0, region of BandP, step 47m-12y): the two properties of the averaged kernel which ym/OneAv asks for.
  V is the kernel of a step with the root fixed, G g the rotation of a point by the constant g, W(x, y) = Σ_g u(g) V(x, G_g y) (ym/RootEnd).
    lf      **V after a power of W is the next power of W**
    rf      **a power of W after V is the next power of W**
    loss    so the loss bound of ym/OneAv holds for W from an exchange inequality of V and a cut U of V, if the cut closed paths carry at most one half of the trace
  The invariance of the sums is asked only for the integrands made of V, as in ym/RootEnd.  The exchange inequality and the bound of the cut paths are hypotheses.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.OneAv

namespace RotMul

open YMChain UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono OrbitCell
open RootEnd (Av ends)
open SU2Char (cN)
open BoxModes (li)
open OneWay (Ow)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A H : Type} (w : A → R) (l : List A) (u : H → R) (m : List H) (V : A → A → R) (G : H → A → A) (mu : H → H → H)
variable (hV : ∀ g x y, V (G g x) (G g y) = V x y) (hG : ∀ g h y, G g (G h y) = G (mu g h) y)
  (hI : ∀ n g x y, I K w l (fun z => K.mul (V x (G g z)) (pow K w V l n (G g z) y)) = I K w l (fun z => K.mul (V x z) (pow K w V l n z y)))
  (hJ : ∀ n g x y, I K u m (fun h => pow K w V l n x (G (mu g h) y)) = I K u m (fun h => pow K w V l n x (G h y)))
  (hI' : ∀ n g x y, I K w l (fun z => K.mul (pow K w V l n x (G g z)) (V (G g z) y)) = I K w l (fun z => K.mul (pow K w V l n x z) (V z y)))
  (u1 : ∀ c, I K u m (fun _ => c) = c)

include hV hG hI hJ u1 in
/-- **V after a power of W** -/
theorem lf (r : Nat) (x y : A) : I K w l (fun z => K.mul (V x z) (pow K w (Av K u m G V) l r z y)) = pow K w (Av K u m G V) l (r + 1) x y := by
  rw [ends K w l u m V G mu hV hG hI hJ u1 (r + 1) x y]
  have e1 : I K w l (fun z => K.mul (V x z) (pow K w (Av K u m G V) l r z y)) = I K w l (fun z => I K u m (fun g => K.mul (V x z) (pow K w V l r z (G g y)))) :=
    I_cg K w l _ _ (fun z => by
      rw [ends K w l u m V G mu hV hG hI hJ u1 r z y]
      exact (I_c K u m (V x z) (fun g => pow K w V l r z (G g y))).symm)
  rw [e1, ← sw2 K w l u m (fun g z => K.mul (V x z) (pow K w V l r z (G g y)))]
  rfl

include hV hG hI hJ hI' u1 in
/-- **a power of W after V** -/
theorem rf (r : Nat) (x y : A) : I K w l (fun z => K.mul (pow K w (Av K u m G V) l r x z) (V z y)) = pow K w (Av K u m G V) l (r + 1) x y := by
  rw [ends K w l u m V G mu hV hG hI hJ u1 (r + 1) x y]
  have e1 : I K w l (fun z => K.mul (pow K w (Av K u m G V) l r x z) (V z y)) = I K w l (fun z => I K u m (fun g => K.mul (pow K w V l r x (G g z)) (V (G g z) (G g y)))) :=
    I_cg K w l _ _ (fun z => by
      rw [ends K w l u m V G mu hV hG hI hJ u1 r x z]
      show K.mul (I K u m (fun g => pow K w V l r x (G g z))) (V z y) = _
      rw [K.mul_comm, ← I_c]
      refine I_cg K u m _ _ (fun g => ?_)
      rw [hV, K.mul_comm])
  rw [e1, ← sw2 K w l u m (fun g z => K.mul (pow K w V l r x (G g z)) (V (G g z) (G g y)))]
  refine I_cg K u m _ _ (fun g => ?_)
  rw [hI' r g x (G g y)]
  exact (PowSym.sg K w l V 0 r x (G g y)).symm

include hV hG hI hJ hI' u1 in
/-- **the loss of the averaged kernel** -/
theorem loss (U : A → A → R) (h1 : O.le K.zero K.one) (U0 : ∀ x y, O.le K.zero (U x y)) (UV : ∀ x y, O.le (U x y) (V x y)) (w0 : ∀ z, O.le K.zero (w z)) (u0 : ∀ g, O.le K.zero (u g))
    (V0 : ∀ x y, O.le K.zero (V x y)) (a n : Nat) (C : List (List A)) (hC : ∀ f : A → R, sm K f (li (fun c => c) C) = sm K f l) (ρ : R) (ρ0 : O.le K.zero ρ) (Hw : Ow K O C (pow K w U l a) (pow K w V l a) ρ)
    (hb : O.le (K.add (K.mul (cN K (a + 1)) (OneAv.Tq K w l V U (Av K u m G V) (a + n))) (K.mul (cN K (a + 1)) (OneAv.Tq K w l V U (Av K u m G V) (a + n))))
      (I K w l (fun p => pow K w (Av K u m G V) l (a + n + 1) p p))) :
    O.le (K.mul (I K w l (fun p => pow K w (Av K u m G V) l (a + n + 1) p p)) (I K w l (fun p => pow K w (Av K u m G V) l (a + n + 1) p p)))
      (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) ρ) (cN K C.length)) (I K w l (fun p => pow K w (Av K u m G V) l (a + n + 1 + (a + n + 1) + 1) p p))) :=
  OneAv.lossA K O w l V U (Av K u m G V) (lf K w l u m V G mu hV hG hI hJ u1) (rf K w l u m V G mu hV hG hI hJ hI' u1) h1 U0 UV w0 V0
    (fun x y => I_nn K O u m u0 _ (fun g => V0 x (G g y))) a n C hC ρ ρ0 Hw hb

end RotMul
#print axioms RotMul.lf
#print axioms RotMul.rf
#print axioms RotMul.loss
