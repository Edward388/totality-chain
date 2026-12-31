/-
  ym/TwDefc — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 94): changes of the variables with a defect.
  ym/TwMove.Chg asks for an exact change of the variables for every function.  A finite sum with positive weights is an integral in the sense of
  ym/TwEven.Itg, but it has such changes only if they permute its points; so for a rule which replaces the integral of Haar that hypothesis is too strong.
  The proofs use much less: one inequality for one exponent.
    Dfc      I(E(q∘T + l)) ≤ I(E(q)) + η, for the one exponent q
    dfc      an exact change of the variables has the defect 0
    two      with it I(E(q_1)) + η ≥ E(m) I(E(q_0)), under the bound of the means of ym/TwPara
    Nbr      the statement of ym/TwNear.Nbr with a defect η ≤ ε V(x,x) V(y,y) and the mean at least −d; OPEN for the box
    nbr      **Nbr gives V(x,y)² ≥ (1 − (d + ε)) V(x,x) V(y,y)**
    far      **and V(x_0,x_{n+1})² ≥ (1 − (n+1)² (d + ε))² V(x_0,x_0) V(x_{n+1},x_{n+1})** when (n+1)² (d + ε) ≤ 1 and V is positive
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwHalf

namespace TwDefc

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwEven (Itg)
open TwPara (ParaMean)
open TwMove (mq Chg)
open TwHops (I2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

/-- **a change of the variables with a defect, for one exponent** -/
def Dfc {X : Type} (I : (X → R) → R) (T : X → X) (l q : X → R) (η : R) : Prop :=
  O.le (I (fun x => E (mq K T l q x))) (K.add (I (fun x => E (q x))) η)

theorem dfc {X : Type} (I : (X → R) → R) (T : X → X) (l q : X → R) (c : Chg K E I T l) : Dfc K O E I T l q K.zero := by
  unfold Dfc
  rw [c q]
  exact R2aAbs.leq K O _ _ (by lib_ring)

include Ea E0 E1 En E2 in
theorem two {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (half : R) (q0 q1 : X → R) (T1 T2 : X → X) (l1 l2 : X → R) (η : R)
    (c1 : Dfc K O E I T1 l1 q1 η) (c2 : Dfc K O E I T2 l2 q1 η) (m : R)
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (h : ParaMean K O E half q0 (mq K T1 l1 q1) (mq K T2 l2 q1) I m) :
    O.le (K.mul (E m) (I (fun x => E (q0 x)))) (K.add (I (fun x => E (q1 x))) η) := by
  refine O.le_trans _ _ _ (TwEven.jen K O E Ea E1 En hI (fun x => E (q0 x)) _ (fun x => En _) m h) ?_
  have a := hI.mo _ _ (TwPara.pt K O E Ea E0 E1 En E2 half q0 (mq K T1 l1 q1) (mq K T2 l2 q1) h1 h0 hh)
  rw [hI.ml, hI.ad] at a
  have b := O.le_trans _ _ _ a (O.add_le_add _ _ _ _ c1 c2)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ b)) ?_
  generalize I (fun x => E (q1 x)) = u
  generalize I (fun x => K.mul (E (q0 x)) _) = v
  have e : K.mul half (K.add (K.add (K.add u η) (K.add u η)) (K.neg (K.mul (tw K) v))) = K.mul (K.mul (tw K) half) (K.add (K.add u η) (K.neg v)) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

section
variable {A X : Type} (I : (X → R) → R) (half : R) (q : A → A → X → R)

/-- **the end points exchanged, with a defect** -/
def Nbr (x y : A) (d ε : R) : Prop :=
  ∃ (T1 T2 : X × X → X × X) (l1 l2 : X × X → R) (m η : R),
    (Dfc K O E (I2 I) T1 l1 (fun z => K.add (q x y z.1) (q y x z.2)) η ∧ Dfc K O E (I2 I) T2 l2 (fun z => K.add (q x y z.1) (q y x z.2)) η) ∧
    ParaMean K O E half (fun z : X × X => K.add (q x x z.1) (q y y z.2)) (mq K T1 l1 (fun z => K.add (q x y z.1) (q y x z.2)))
      (mq K T2 l2 (fun z => K.add (q x y z.1) (q y x z.2))) (I2 I) m ∧ O.le (K.neg d) m ∧
    O.le η (K.mul ε (K.mul (I (fun z => E (q x x z))) (I (fun z => E (q y y z)))))

variable (hI : Itg K O X I) (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one)
  (sy : ∀ x y, I (fun z => E (q y x z)) = I (fun z => E (q x y z)))

include Ea E0 E1 En E2 hI h1 h0 hh sy in
theorem nbr (x y : A) (d ε : R) (h : Nbr K O E I half q x y d ε) :
    O.le (K.mul (K.add K.one (K.neg (K.add d ε))) (K.mul (I (fun z => E (q x x z))) (I (fun z => E (q y y z))))) (K.mul (I (fun z => E (q x y z))) (I (fun z => E (q x y z)))) := by
  obtain ⟨T1, T2, l1, l2, m, η, c, p, hd, he⟩ := h
  have a := two K O E Ea E0 E1 En E2 (TwHops.it2 K O hI) half _ (fun z : X × X => K.add (q x y z.1) (q y x z.2)) T1 T2 l1 l2 η c.1 c.2 m h1 h0 hh p
  rw [TwHops.fac K O E Ea hI (q x x) (q y y), TwHops.fac K O E Ea hI (q x y) (q y x), sy x y] at a
  have b := O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) hd) (E1 m)
  have z := O.mul_nonneg _ _ (TwRoad.inn K O hI (fun z => E (q x x z)) (fun _ => En _)) (TwRoad.inn K O hI (fun z => E (q y y z)) (fun _ => En _))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ z (to_sub K O _ _ b)) (to_sub K O _ _ a)) (to_sub K O _ _ he)) ?_
  generalize I (fun z => E (q x x z)) = s
  generalize I (fun z => E (q y y z)) = t
  generalize I (fun z => E (q x y z)) = v
  generalize E m = w
  lib_ring

include Ea E0 E1 En E2 hI h1 h0 hh sy in
/-- **distant points** -/
theorem far (u : A → R) (hp : TwAngl.Ps3 K O (fun x y => I (fun z => E (q x y z)))) (hu : ∀ x, K.mul (K.mul (u x) (u x)) (I (fun z => E (q x x z))) = K.one)
    (u0 : ∀ x, O.le K.zero (u x)) (p : Nat → A) (d ε : R) (r : Nat → R) (r0 : ∀ k, O.le K.zero (r k)) (hr : ∀ k, K.mul (r k) (cN K (k + 1)) = K.one)
    (h : ∀ j, Nbr K O E I half q (p j) (p (j + 1)) d ε) (n : Nat) (hd : O.le (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.add d ε)) K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.add d ε)))) (K.add K.one (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.add d ε)))))
        (K.mul (I (fun z => E (q (p 0) (p 0) z))) (I (fun z => E (q (p (n + 1)) (p (n + 1)) z)))))
      (K.mul (I (fun z => E (q (p 0) (p (n + 1)) z))) (I (fun z => E (q (p 0) (p (n + 1)) z)))) :=
  TwAngl.ovl K O (fun x y => I (fun z => E (q x y z))) u hp hu u0 (fun _ _ => TwRoad.inn K O hI _ (fun _ => En _)) h1 half h0 hh p (K.add d ε) r r0 hr
    (fun j => nbr K O E Ea E0 E1 En E2 I half q hI h1 h0 hh sy (p j) (p (j + 1)) d ε (h j)) n hd
end

end TwDefc
#print axioms TwDefc.dfc
#print axioms TwDefc.two
#print axioms TwDefc.nbr
#print axioms TwDefc.far
