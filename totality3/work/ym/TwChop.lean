/-
  ym/TwChop — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 101): the comparison of neighbours with a cut-off of the
  large fields.
  χ ≥ 0 is a weight of the small fields, J(f) = I(χ f).
    chop     **J is again an integral in the sense of ym/TwEven.Itg**
    rel      the comparison of ym/TwRule.rel with every condition asked for on the small fields only: if I(P_0) ≤ J(P_0) + ε₀ I(P_0) and χ P_1 ≤ P_1 then
             E(m) (1 − ε₀) I(P_0) ≤ c (c I(P_1) + η)
    Nbr      the statement for two neighbouring points with a cut-off on the two copies (OPEN for the box)
    nbr      **Nbr with 1 − d' ≤ g ((1 − d)(1 − ε₀) − ε), g c² = 1, gives V(x,y)² ≥ (1 − d') V(x,x) V(y,y)**
  That a map leaves the small fields is part of the defect η.  A cut-off of all plaquettes at once can be used only for boxes with a power of the side below
  the coupling parameter, the region of ym/BandPoly.BandP; there parts which grow like the square of the side over the coupling parameter do no harm (an
  estimate).  Larger boxes need another argument.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwRule

namespace TwChop

open YMChain QBinom UVRec GaussLoss
open TwEven (Itg)
open TwPara (ParaMean)
open TwMove (mq)
open TwHops (I2)
open TwDefc (Dfc)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the integral over the small fields -/
def J {X : Type} (I : (X → R) → R) (χ : X → R) (f : X → R) : R := I (fun x => K.mul (χ x) (f x))

/-- **it is an integral** -/
theorem chop {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (χ : X → R) (χ0 : ∀ x, O.le K.zero (χ x)) : Itg K O X (J K I χ) where
  ad := fun f g => (TwHops.cg K O hI (fun x => K.mul (χ x) (K.add (f x) (g x))) (fun x => K.add (K.mul (χ x) (f x)) (K.mul (χ x) (g x))) (fun x => by
    show K.mul (χ x) (K.add (f x) (g x)) = K.add (K.mul (χ x) (f x)) (K.mul (χ x) (g x))
    generalize χ x = a
    generalize f x = b
    generalize g x = c
    lib_ring)).trans (hI.ad _ _)
  mo := fun f g h => hI.mo _ _ (fun x => of_cert K O _ _ _ (O.mul_nonneg _ _ (χ0 x) (to_sub K O _ _ (h x))) (by lib_ring))
  ml := fun c f => (TwHops.cg K O hI (fun x => K.mul (χ x) (K.mul c (f x))) (fun x => K.mul c (K.mul (χ x) (f x))) (fun x => by
    show K.mul (χ x) (K.mul c (f x)) = K.mul c (K.mul (χ x) (f x))
    generalize χ x = a
    generalize f x = b
    lib_ring)).trans (hI.ml _ _)

variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

include Ea E0 E1 En E2 in
/-- **the comparison on the small fields** -/
theorem rel {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (χ : X → R) (χ0 : ∀ x, O.le K.zero (χ x)) (half : R) (P0 P1 q0 q1 : X → R) (c ε0 : R) (c0 : O.le K.zero c)
    (bad : O.le (I P0) (K.add (J K I χ P0) (K.mul ε0 (I P0)))) (cut : ∀ x, O.le (K.mul (χ x) (P1 x)) (P1 x))
    (p0 : ∀ x, O.le (K.mul (χ x) (P0 x)) (K.mul c (K.mul (χ x) (E (q0 x))))) (p1 : ∀ x, O.le (K.mul (χ x) (E (q1 x))) (K.mul c (K.mul (χ x) (P1 x))))
    (T1 T2 : X → X) (l1 l2 : X → R) (η : R) (c1 : Dfc K O E (J K I χ) T1 l1 q1 η) (c2 : Dfc K O E (J K I χ) T2 l2 q1 η) (m : R)
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (h : ParaMean K O E half q0 (mq K T1 l1 q1) (mq K T2 l2 q1) (J K I χ) m) :
    O.le (K.mul (K.mul (E m) (K.add K.one (K.neg ε0))) (I P0)) (K.mul c (K.add (K.mul c (I P1)) η)) := by
  have a := TwDefc.two K O E Ea E0 E1 En E2 (chop K O hI χ χ0) half q0 q1 T1 T2 l1 l2 η c1 c2 m h1 h0 hh h
  have b : O.le (J K I χ P0) (K.mul c (J K I χ (fun x => E (q0 x)))) := by
    have b := hI.mo _ _ p0
    rw [hI.ml] at b
    exact b
  have d : O.le (J K I χ (fun x => E (q1 x))) (K.mul c (J K I χ P1)) := by
    have d := hI.mo _ _ p1
    rw [hI.ml] at d
    exact d
  have e : O.le (J K I χ P1) (I P1) := hI.mo _ _ cut
  revert a b d e bad
  generalize J K I χ (fun x => E (q0 x)) = s
  generalize J K I χ (fun x => E (q1 x)) = t
  generalize J K I χ P0 = u'
  generalize J K I χ P1 = v'
  generalize I P0 = u
  generalize I P1 = v
  intro bad a b d e
  have f := nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ c0 (to_sub K O _ _ a)) (O.mul_nonneg _ _ (En m) (to_sub K O _ _ b)))
    (O.mul_nonneg _ _ c0 (to_sub K O _ _ d))) (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 c0) (to_sub K O _ _ e)) (O.mul_nonneg _ _ (En m) (to_sub K O _ _ bad)))
  refine of_cert K O _ _ _ f ?_
  generalize E m = z
  lib_ring

section
variable {A X : Type} (I : (X → R) → R) (half : R) (w : A → A → X → R)

/-- **neighbouring points, with a cut-off on the two copies** -/
def Nbr (x y : A) (c d ε ε0 : R) : Prop :=
  ∃ (χ : X × X → R) (q0 q1 : X × X → R) (T1 T2 : X × X → X × X) (l1 l2 : X × X → R) (m η : R),
    ((∀ z, O.le K.zero (χ z)) ∧ (∀ z : X × X, O.le (K.mul (χ z) (K.mul (w x y z.1) (w y x z.2))) (K.mul (w x y z.1) (w y x z.2)))) ∧
    O.le (I2 I (fun z : X × X => K.mul (w x x z.1) (w y y z.2))) (K.add (J K (I2 I) χ (fun z : X × X => K.mul (w x x z.1) (w y y z.2)))
      (K.mul ε0 (I2 I (fun z : X × X => K.mul (w x x z.1) (w y y z.2))))) ∧
    ((∀ z : X × X, O.le (K.mul (χ z) (K.mul (w x x z.1) (w y y z.2))) (K.mul c (K.mul (χ z) (E (q0 z))))) ∧
      (∀ z : X × X, O.le (K.mul (χ z) (E (q1 z))) (K.mul c (K.mul (χ z) (K.mul (w x y z.1) (w y x z.2)))))) ∧
    (Dfc K O E (J K (I2 I) χ) T1 l1 q1 η ∧ Dfc K O E (J K (I2 I) χ) T2 l2 q1 η) ∧ ParaMean K O E half q0 (mq K T1 l1 q1) (mq K T2 l2 q1) (J K (I2 I) χ) m ∧
    O.le (K.neg d) m ∧ O.le (K.mul c η) (K.mul ε (K.mul (I (w x x)) (I (w y y))))

include Ea E0 E1 En E2 in
theorem nbr (hI : Itg K O X I) (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (w0 : ∀ x y z, O.le K.zero (w x y z))
    (sy : ∀ x y, I (w y x) = I (w x y)) (x y : A) (c d ε ε0 d' g : R) (c0 : O.le K.zero c) (e0 : O.le ε0 K.one) (g0 : O.le K.zero g) (hg : K.mul g (K.mul c c) = K.one)
    (hd : O.le (K.add K.one (K.neg d')) (K.mul g (K.add (K.mul (K.add K.one (K.neg d)) (K.add K.one (K.neg ε0))) (K.neg ε)))) (h : Nbr K O E I half w x y c d ε ε0) :
    O.le (K.mul (K.add K.one (K.neg d')) (K.mul (I (w x x)) (I (w y y)))) (K.mul (I (w x y)) (I (w x y))) := by
  obtain ⟨χ, q0, q1, T1, T2, l1, l2, m, η, χc, bad, p, k, r, hm, he⟩ := h
  have a := rel K O E Ea E0 E1 En E2 (TwHops.it2 K O hI) χ χc.1 half (fun z : X × X => K.mul (w x x z.1) (w y y z.2)) (fun z : X × X => K.mul (w x y z.1) (w y x z.2)) q0 q1 c ε0 c0
    bad χc.2 p.1 p.2 T1 T2 l1 l2 η k.1 k.2 m h1 h0 hh r
  rw [TwRule.fac K O hI (w x x) (w y y), TwRule.fac K O hI (w x y) (w y x), sy x y] at a
  have z := O.mul_nonneg _ _ (TwRoad.inn K O hI (w x x) (w0 x x)) (TwRoad.inn K O hI (w y y) (w0 y y))
  have b := O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) hm) (E1 m)
  have e1 := to_sub K O _ _ e0
  clear bad p k r
  revert a z he
  generalize I (w x x) = s
  generalize I (w y y) = t
  generalize I (w x y) = v
  revert b
  generalize E m = u
  intro b he a z
  have e := nn_add K O _ _ (O.mul_nonneg _ _ g0 (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ e1 z) (to_sub K O _ _ b)) (to_sub K O _ _ a)) (to_sub K O _ _ he)))
    (O.mul_nonneg _ _ z (to_sub K O _ _ hd))
  refine of_cert K O _ _ _ e ?_
  have f : K.add (K.mul g (K.add (K.add (K.mul (K.mul (K.add K.one (K.neg ε0)) (K.mul s t)) (K.add u (K.neg (K.add K.one (K.neg d)))))
      (K.add (K.mul c (K.add (K.mul c (K.mul v v)) η)) (K.neg (K.mul (K.mul u (K.add K.one (K.neg ε0))) (K.mul s t))))) (K.add (K.mul ε (K.mul s t)) (K.neg (K.mul c η)))))
      (K.mul (K.mul s t) (K.add (K.mul g (K.add (K.mul (K.add K.one (K.neg d)) (K.add K.one (K.neg ε0))) (K.neg ε))) (K.neg (K.add K.one (K.neg d'))))) =
      K.add (K.mul (K.mul g (K.mul c c)) (K.mul v v)) (K.neg (K.mul (K.add K.one (K.neg d')) (K.mul s t))) := by lib_ring
  rw [f, hg]
  lib_ring
end

end TwChop
#print axioms TwChop.chop
#print axioms TwChop.rel
#print axioms TwChop.nbr
