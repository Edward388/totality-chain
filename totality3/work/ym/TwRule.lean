/-
  ym/TwRule — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 98): the overlap of neighbours for weights which are
  only nearly exponentials, and finite rules as integrals.
  The weights of the truncated action are polynomials, and their integral of Haar is a finite sum with weights ≥ 0 (ym/CubLink.tens, ym/CubSph.cub).
    fin      **a finite sum with weights ≥ 0 is an integral in the sense of ym/TwEven.Itg**, for all functions
    fac      the integral over two copies of a product is the product
    rel      P_0 ≤ c E(q_0), E(q_1) ≤ c P_1, two changes of the variables with the defect η for q_1 and the bound m of the means give
             E(m) I(P_0) ≤ c (c I(P_1) + η)
    Nbr      the statement for two neighbouring points with weights w x y z in place of exponentials, OPEN for the box
    nbr      **Nbr with 1 − d' ≤ g (1 − d − ε), g c² = 1, gives V(x,y)² ≥ (1 − d') V(x,x) V(y,y), V(x,y) = I(w x y)**
  This is the hypothesis of ym/SliceAng.ang, up to the passage between the rationals and the ring in which E lives, which is not done here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwDefc

namespace TwRule

open YMChain QBinom UVRec GaussLoss
open GaussSum (sm)
open TwEven (Itg)
open TwPara (ParaMean)
open TwMove (mq)
open TwHops (I2)
open TwDefc (Dfc)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a finite rule -/
def Fs {X : Type} (w : X → R) (l : List X) (f : X → R) : R := sm K (fun x => K.mul (w x) (f x)) l

/-- **a finite rule is an integral** -/
theorem fin {X : Type} (w : X → R) (w0 : ∀ x, O.le K.zero (w x)) (l : List X) : Itg K O X (Fs K w l) where
  ad := fun f g => (CellLoss.sm_cg K (fun x => K.mul (w x) (K.add (f x) (g x))) (fun x => K.add (K.mul (w x) (f x)) (K.mul (w x) (g x))) (fun x => by
    show K.mul (w x) (K.add (f x) (g x)) = K.add (K.mul (w x) (f x)) (K.mul (w x) (g x))
    generalize w x = a
    generalize f x = b
    generalize g x = c
    lib_ring) l).trans (CellLoss.sm_ad K _ _ l)
  mo := fun f g h => CellLoss.sm_mo K O _ _ l (fun x _ => of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (h x))) (by lib_ring))
  ml := fun c f => (CellLoss.sm_cg K (fun x => K.mul (w x) (K.mul c (f x))) (fun x => K.mul c (K.mul (w x) (f x))) (fun x => by
    show K.mul (w x) (K.mul c (f x)) = K.mul c (K.mul (w x) (f x))
    generalize w x = a
    generalize f x = b
    lib_ring) l).trans (CellLoss.sm_sc K c _ l)

theorem fac {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (f g : X → R) : I2 I (fun z : X × X => K.mul (f z.1) (g z.2)) = K.mul (I f) (I g) := by
  show I (fun x => I (fun y => K.mul (f x) (g y))) = _
  have a : ∀ x, I (fun y => K.mul (f x) (g y)) = K.mul (I g) (f x) := fun x => (hI.ml (f x) g).trans (K.mul_comm _ _)
  rw [TwHops.cg K O hI _ _ a, hI.ml]
  exact K.mul_comm _ _

variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

include Ea E0 E1 En E2 in
/-- **weights near exponentials** -/
theorem rel {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (half : R) (P0 P1 q0 q1 : X → R) (c : R) (c0 : O.le K.zero c) (p0 : ∀ x, O.le (P0 x) (K.mul c (E (q0 x))))
    (p1 : ∀ x, O.le (E (q1 x)) (K.mul c (P1 x))) (T1 T2 : X → X) (l1 l2 : X → R) (η : R) (c1 : Dfc K O E I T1 l1 q1 η) (c2 : Dfc K O E I T2 l2 q1 η) (m : R)
    (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (h : ParaMean K O E half q0 (mq K T1 l1 q1) (mq K T2 l2 q1) I m) :
    O.le (K.mul (E m) (I P0)) (K.mul c (K.add (K.mul c (I P1)) η)) := by
  have a := TwDefc.two K O E Ea E0 E1 En E2 hI half q0 q1 T1 T2 l1 l2 η c1 c2 m h1 h0 hh h
  have b := hI.mo _ _ p0
  have d := hI.mo _ _ p1
  rw [hI.ml] at b d
  have e := nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ c0 (to_sub K O _ _ a)) (O.mul_nonneg _ _ (En m) (to_sub K O _ _ b))) (O.mul_nonneg _ _ c0 (to_sub K O _ _ d))
  refine of_cert K O _ _ _ e ?_
  generalize I (fun x => E (q0 x)) = s
  generalize I (fun x => E (q1 x)) = t
  generalize I P0 = u
  generalize I P1 = v
  generalize E m = z
  lib_ring

section
variable {A X : Type} (I : (X → R) → R) (half : R) (w : A → A → X → R)

/-- **neighbouring points, for weights** -/
def Nbr (x y : A) (c d ε : R) : Prop :=
  ∃ (q0 q1 : X × X → R) (T1 T2 : X × X → X × X) (l1 l2 : X × X → R) (m η : R),
    ((∀ z : X × X, O.le (K.mul (w x x z.1) (w y y z.2)) (K.mul c (E (q0 z)))) ∧ (∀ z : X × X, O.le (E (q1 z)) (K.mul c (K.mul (w x y z.1) (w y x z.2))))) ∧
    (Dfc K O E (I2 I) T1 l1 q1 η ∧ Dfc K O E (I2 I) T2 l2 q1 η) ∧ ParaMean K O E half q0 (mq K T1 l1 q1) (mq K T2 l2 q1) (I2 I) m ∧
    O.le (K.neg d) m ∧ O.le (K.mul c η) (K.mul ε (K.mul (I (w x x)) (I (w y y))))

include Ea E0 E1 En E2 in
theorem nbr (hI : Itg K O X I) (h1 : O.le K.zero K.one) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (w0 : ∀ x y z, O.le K.zero (w x y z))
    (sy : ∀ x y, I (w y x) = I (w x y)) (x y : A) (c d ε d' g : R) (c0 : O.le K.zero c) (g0 : O.le K.zero g) (hg : K.mul g (K.mul c c) = K.one)
    (hd : O.le (K.add K.one (K.neg d')) (K.mul g (K.add (K.add K.one (K.neg d)) (K.neg ε)))) (h : Nbr K O E I half w x y c d ε) :
    O.le (K.mul (K.add K.one (K.neg d')) (K.mul (I (w x x)) (I (w y y)))) (K.mul (I (w x y)) (I (w x y))) := by
  obtain ⟨q0, q1, T1, T2, l1, l2, m, η, p, k, r, hm, he⟩ := h
  have a := rel K O E Ea E0 E1 En E2 (TwHops.it2 K O hI) half (fun z : X × X => K.mul (w x x z.1) (w y y z.2)) (fun z : X × X => K.mul (w x y z.1) (w y x z.2)) q0 q1 c c0
    p.1 p.2 T1 T2 l1 l2 η k.1 k.2 m h1 h0 hh r
  rw [fac K O hI (w x x) (w y y), fac K O hI (w x y) (w y x), sy x y] at a
  have z := O.mul_nonneg _ _ (TwRoad.inn K O hI (w x x) (w0 x x)) (TwRoad.inn K O hI (w y y) (w0 y y))
  have b := O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) hm) (E1 m)
  revert a z he
  generalize I (w x x) = s
  generalize I (w y y) = t
  generalize I (w x y) = v
  revert b
  generalize E m = u
  intro b he a z
  have e := nn_add K O _ _ (O.mul_nonneg _ _ g0 (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ z (to_sub K O _ _ b)) (to_sub K O _ _ a)) (to_sub K O _ _ he)))
    (O.mul_nonneg _ _ z (to_sub K O _ _ hd))
  refine of_cert K O _ _ _ e ?_
  have f : K.add (K.mul g (K.add (K.add (K.mul (K.mul s t) (K.add u (K.neg (K.add K.one (K.neg d)))))
      (K.add (K.mul c (K.add (K.mul c (K.mul v v)) η)) (K.neg (K.mul u (K.mul s t))))) (K.add (K.mul ε (K.mul s t)) (K.neg (K.mul c η)))))
      (K.mul (K.mul s t) (K.add (K.mul g (K.add (K.add K.one (K.neg d)) (K.neg ε))) (K.neg (K.add K.one (K.neg d'))))) =
      K.add (K.mul (K.mul g (K.mul c c)) (K.mul v v)) (K.neg (K.mul (K.add K.one (K.neg d')) (K.mul s t))) := by lib_ring
  rw [f, hg]
  lib_ring
end

end TwRule
#print axioms TwRule.fin
#print axioms TwRule.fac
#print axioms TwRule.rel
#print axioms TwRule.nbr
