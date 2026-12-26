/-
  ym/RootFour — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the lattice artefact of one plaquette when the side of the box is doubled.
  If a plaquette of the coarse box has holonomy q^4 with q a unit quaternion, it can be filled by four plaquettes of the fine box with
  holonomy q each; in four dimensions there are four such sheets over it, so the fine action over it is 16 a, a = 1 − re q.
    re4        re q^4 = (w² − |v|²)² − 4 w² |v|²  for every q = w + v
    split_eq   **16 a = (1 − re q^4) + 8 ((a (a − 2))² + a²)** for unit q: the change of the action, with no error term
    coarse_le  1 − re q^4 ≤ 16 a: the fine action is never smaller
    fine_le    **16 a ≤ (1 − re q^4) + 40 a²**: the artefact is of second order in the fine defect
  Status: algebra of one quaternion, over every ordered commutative ring.  It is the first ingredient for a bound of the increase of the
  least action of the flux by a constant over L²; the filling of a whole configuration is not in this file.
  Lean 4 core only, no axioms.
-/
import ym.TwistGap

namespace RootFour

open YMChain QBinom UVRec TwistGap

variable {R : Type} (K : DetChain.CRing R)

def tw (x : R) : R := K.add x x
/-- eight times -/
def e8 (x : R) : R := tw K (tw K (tw K x))
/-- the defect 1 − re q -/
def de (q : H4 R) : R := K.add K.one (K.neg q.w)
def p2 (q : H4 R) : H4 R := qm K q q
def p4 (q : H4 R) : H4 R := p2 K (p2 K q)

theorem re4 (q : H4 R) : (p4 K q).w =
    K.add (K.mul (K.add (K.mul q.w q.w) (K.neg (nr K q.v))) (K.add (K.mul q.w q.w) (K.neg (nr K q.v)))) (K.neg (tw K (tw K (K.mul (K.mul q.w q.w) (nr K q.v))))) := by
  cases q with | mk a0 av =>
  cases av
  dsimp only [p4, p2, qm, nr, dot, cr, ad, sc, tw]
  lib_ring

/-- the vector part of a unit quaternion in terms of the defect -/
theorem nr_de (q : H4 R) (h : qn K q = K.one) : nr K q.v = K.mul (de K q) (K.add K.one q.w) := by
  have e : nr K q.v = K.add (qn K q) (K.neg (K.mul q.w q.w)) := by
    unfold qn
    generalize nr K q.v = n
    lib_ring
  rw [e, h]
  unfold de
  lib_ring

/-- **the artefact of one plaquette, exactly** -/
theorem split_eq (q : H4 R) (h : qn K q = K.one) :
    tw K (e8 K (de K q)) = K.add (de K (p4 K q)) (e8 K (K.add (K.mul (K.mul (de K q) (K.add K.one q.w)) (K.mul (de K q) (K.add K.one q.w))) (K.mul (de K q) (de K q)))) := by
  have e : de K (p4 K q) = K.add K.one (K.neg (p4 K q).w) := rfl
  rw [e, re4, nr_de K q h]
  dsimp only [e8, tw, de]
  generalize q.w = w
  lib_ring

variable (O : ORing K)

theorem tw_nn (x : R) (h : O.le K.zero x) : O.le K.zero (tw K x) := nn_add K O _ _ h h
theorem e8_nn (x : R) (h : O.le K.zero x) : O.le K.zero (e8 K x) := tw_nn K O _ (tw_nn K O _ (tw_nn K O _ h))

/-- the defect of a unit quaternion is not negative -/
theorem tde_nn (q : H4 R) (h : qn K q = K.one) : O.le K.zero (tw K (de K q)) := by
  have e : tw K (de K q) = K.add (K.mul (de K q) (de K q)) (nr K q.v) := by
    rw [nr_de K q h]
    dsimp only [tw, de]
    lib_ring
  rw [e]
  exact nn_add K O _ _ (sq0 K O _) (nr0 K O _)

theorem coarse_le (q : H4 R) (h : qn K q = K.one) : O.le (de K (p4 K q)) (tw K (e8 K (de K q))) := by
  refine of_cert K O _ _ _ (e8_nn K O _ (nn_add K O _ _ (sq0 K O (K.mul (de K q) (K.add K.one q.w))) (sq0 K O (de K q)))) ?_
  rw [split_eq K q h]
  generalize de K (p4 K q) = x
  generalize e8 K _ = y
  lib_ring

/-- **the artefact is of second order** -/
theorem fine_le (q : H4 R) (h : qn K q = K.one) :
    O.le (tw K (e8 K (de K q))) (K.add (de K (p4 K q)) (e8 K (K.add (tw K (tw K (K.mul (de K q) (de K q)))) (K.mul (de K q) (de K q))))) := by
  refine of_cert K O _ _ _ (e8_nn K O _ (nn_add K O _ _ (O.mul_nonneg _ _ (sq0 K O (de K q)) (nr0 K O q.v)) (O.mul_nonneg _ _ (sq0 K O (de K q)) (tde_nn K O q h)))) ?_
  rw [split_eq K q h, nr_de K q h]
  generalize de K (p4 K q) = x
  dsimp only [e8, tw, de]
  generalize q.w = w
  lib_ring

end RootFour

#print axioms RootFour.re4
#print axioms RootFour.split_eq
#print axioms RootFour.coarse_le
#print axioms RootFour.fine_le
