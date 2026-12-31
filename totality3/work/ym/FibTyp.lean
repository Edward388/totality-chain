/-
  ym/FibTyp — T45, CL1-b3 (Band0, region of BandP, step 47m-10b): the loss of a fibre when the first and the last steps are close to a product on typical
  configurations only.
  g(y,z) ≥ 0 is a weight of the typical pairs, A' = g A.
    rest     e(y) = h(y,y) - h'(y,y), h' with A' in the place of A
    Typ      **the statement (OPEN for the slice)**: u W ≤ A everywhere, g A ≤ c u W, and the closed paths which are not typical at one of the two times carry
             at most the part δ of the trace
    typ      **Typ gives ((1 - δ) t)² ≤ c⁴ Σ Σ h(y,y')²**, so with δ = 1/2 the loss of the fibre is at most 4 c⁴
  The pointwise form ym/FibOne.Near is too strong for a time side of the order of the space side: there the lowest modes are not yet in their ground state, and
  on the largest of the small fields the ratio of A to a product is not bounded.  On typical fields the sum over the modes of e^(-ω a) times the action of the
  mode is expected to be bounded for all boxes (an estimate, not proved).  Finite sums over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FibOne

namespace FibTyp

open YMChain UVRec GaussSum CellLoss
open FibOne (mk3)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {Y Z : Type} (l : List Z) (M : Z → Z → R) (A : Y → Z → R) (w : Y → R) (ly : List Y)

/-- the kernel on the typical pairs -/
def At (g : Y → Z → R) (y : Y) (z : Z) : R := K.mul (g y z) (A y z)
/-- the closed paths which are not typical -/
def rest (g : Y → Z → R) (y : Y) : R := K.add (mk3 K l M (A y) (A y)) (K.neg (mk3 K l M (At K A g y) (At K A g y)))

/-- **close to a product on typical configurations (open for the slice)** -/
def Typ (c δ : R) : Prop :=
  ∃ (u : Y → R) (W : Z → R) (g : Y → Z → R), ((∀ y, O.le K.zero (u y)) ∧ (∀ z, O.le K.zero (W z)) ∧ ∀ y z, O.le K.zero (g y z)) ∧
    (∀ y z, O.le (K.mul (u y) (W z)) (A y z)) ∧ (∀ y z, O.le (K.mul (g y z) (A y z)) (K.mul (K.mul c (u y)) (W z))) ∧
    O.le (sm K (fun y => K.mul (w y) (rest K l M A g y)) ly) (K.mul δ (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly))

/-- **the loss of the fibre from typical configurations** -/
theorem typ (M0 : ∀ z z', O.le K.zero (M z z')) (w0 : ∀ y, O.le K.zero (w y)) (A0 : ∀ y z, O.le K.zero (A y z)) (c δ : R) (c0 : O.le K.zero c)
    (d1 : O.le δ K.one) (T : Typ K O l M A w ly c δ) :
    O.le (K.mul (K.mul (K.add K.one (K.neg δ)) (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly)) (K.mul (K.add K.one (K.neg δ)) (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly)))
      (K.mul (K.mul (K.mul c c) (K.mul c c)) (sm K (fun y => K.mul (w y) (sm K (fun y' => K.mul (w y') (K.mul (mk3 K l M (A y) (A y')) (mk3 K l M (A y) (A y')))) ly)) ly)) := by
  obtain ⟨u, W, g, ⟨u0, W0, g0⟩, lw, uw, he⟩ := T
  have p0 : ∀ a b : Z → R, (∀ z, O.le K.zero (a z)) → (∀ z, O.le K.zero (b z)) → O.le K.zero (mk3 K l M a b) := fun a b a0 b0 =>
    sm_nn K O _ l (fun z _ => sm_nn K O _ l (fun z' _ => O.mul_nonneg _ _ (O.mul_nonneg _ _ (a0 z) (M0 z z')) (b0 z')))
  have t0 : O.le K.zero (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly) := sm_nn K O _ ly (fun y _ => O.mul_nonneg _ _ (w0 y) (p0 _ _ (A0 y) (A0 y)))
  exact FibOne.loss K O u w ly w0 (fun y y' => mk3 K l M (A y) (A y')) (mk3 K l M W W) (K.mul c c) δ (rest K l M A g) (p0 _ _ W0 W0) (O.mul_nonneg _ _ c0 c0) u0
    (fun y y' => FibOne.lo K O l M M0 A u W u0 W0 lw y y')
    (fun y => of_cert K O _ _ _ (to_sub K O _ _ (FibOne.up K O l M M0 (At K A g) u W (fun y z => O.mul_nonneg _ _ (g0 y z) (A0 y z)) c uw y)) (by
      unfold rest
      generalize mk3 K l M (At K A g y) (At K A g y) = s
      generalize mk3 K l M (A y) (A y) = s'
      generalize mk3 K l M W W = q
      generalize u y = r
      lib_ring))
    he (O.mul_nonneg _ _ (to_sub K O _ _ d1) t0)

end FibTyp
#print axioms FibTyp.typ
