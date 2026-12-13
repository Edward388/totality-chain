/-
  ym/ApproxCS — T45C-g5 step c7: the Cauchy–Schwarz step with approximate coefficients (pure rational algebra).
  For the form Q(x, y; p, q, r) = x² p + xy (2q) + y² r:
    form_approx   if |p − p′|, |q − q′|, |r − r′| ≤ η (η ≥ 0) and |x| = px, |y| = py, then
                  Q(x, y; p′, q′, r′) ≥ Q(x, y; p, q, r) − (px + py)² η
    cs_approx     if Q(q, −p; p, q, r) ≥ −E then p (p r − q²) ≥ −E
  so a form that is ≥ −(error) at a truncation order passes, with an extra (px + py)² η, to rational approximants
  of its coefficients (the limit values).
  Lean 4 core only, no axioms.
-/
import ym.LatLimU

namespace ApproxCS

open LibRat LibRing Open.YangMillsC.RatORing

/-- the form x² p + xy (2q) + y² r -/
def qf (x y p q r : Q) : Q :=
  ratR.add (ratR.add (ratR.mul (ratR.mul x x) p) (ratR.mul (ratR.mul x y) (ratR.add q q))) (ratR.mul (ratR.mul y y) r)

/-- |a − b| ≤ η as two inequalities -/
def Near (η a b : Q) : Prop := ratPos.nn (sub ratR η (ratR.add a (ratR.neg b))) ∧
  ratPos.nn (sub ratR η (ratR.add b (ratR.neg a)))

theorem nn2 (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) : ratPos.nn (ratR.mul a b) := ratPos.nn_mul _ _ ha hb

theorem nnle (a : Q) (h : ratO.le ratR.zero a) : ratPos.nn a := nn_of_eq (by unfold sub; lib_ring) h

/-- one diagonal term: x² (p′ − p) + px² η ≥ 0 when x = ±px -/
theorem diag (x px η p p' : Q) (hpx : ratPos.nn px) (ex : x = px ∨ x = ratR.neg px) (hn : Near η p p') :
    ratPos.nn (ratR.add (ratR.mul (ratR.mul x x) (ratR.add p' (ratR.neg p))) (ratR.mul (ratR.mul px px) η)) := by
  have hsq : ratR.mul x x = ratR.mul px px := by
    cases ex with
    | inl e => rw [e]
    | inr e => rw [e]; lib_ring
  rw [hsq]
  exact nn_of_eq (by unfold sub; lib_ring) (nn2 _ _ (nn2 _ _ hpx hpx) hn.1)

/-- the cross term: xy (2(q′ − q)) + 2 px py η ≥ 0 when x = ±px, y = ±py -/
theorem cross (x y px py η q q' : Q) (hpx : ratPos.nn px) (hpy : ratPos.nn py) (ex : x = px ∨ x = ratR.neg px)
    (ey : y = py ∨ y = ratR.neg py) (hn : Near η q q') :
    ratPos.nn (ratR.add (ratR.mul (ratR.mul x y) (ratR.add (ratR.add q' (ratR.neg q)) (ratR.add q' (ratR.neg q))))
      (ratR.mul (ratR.add (ratR.mul px py) (ratR.mul px py)) η)) := by
  have h2 : ratPos.nn (ratR.add (ratR.mul px py) (ratR.mul px py)) := ratPos.nn_add _ _ (nn2 _ _ hpx hpy) (nn2 _ _ hpx hpy)
  cases ex with
  | inl e1 =>
    cases ey with
    | inl e2 => rw [e1, e2]; exact nn_of_eq (by unfold sub; lib_ring) (nn2 _ _ h2 hn.1)
    | inr e2 => rw [e1, e2]; exact nn_of_eq (by unfold sub; lib_ring) (nn2 _ _ h2 hn.2)
  | inr e1 =>
    cases ey with
    | inl e2 => rw [e1, e2]; exact nn_of_eq (by unfold sub; lib_ring) (nn2 _ _ h2 hn.2)
    | inr e2 => rw [e1, e2]; exact nn_of_eq (by unfold sub; lib_ring) (nn2 _ _ h2 hn.1)

/-- **the form with approximate coefficients** -/
theorem form_approx (x y px py η p q r p' q' r' : Q) (hpx : ratPos.nn px) (hpy : ratPos.nn py)
    (ex : x = px ∨ x = ratR.neg px) (ey : y = py ∨ y = ratR.neg py)
    (hp : Near η p p') (hq : Near η q q') (hr : Near η r r') :
    ratO.le (ratR.add (qf x y p q r) (ratR.neg (ratR.mul (ratR.mul (ratR.add px py) (ratR.add px py)) η)))
      (qf x y p' q' r') := by
  have s := ratPos.nn_add _ _ (ratPos.nn_add _ _ (diag x px η p p' hpx ex hp)
    (cross x y px py η q q' hpx hpy ex ey hq)) (diag y py η r r' hpy ey hr)
  unfold qf
  exact nn_of_eq (by unfold sub; lib_ring) s

/-- **Cauchy–Schwarz from the form at (q, −p)** -/
theorem cs_approx (p q r E : Q) (h : ratO.le (ratR.neg E) (qf q (ratR.neg p) p q r)) :
    ratO.le (ratR.neg E) (ratR.mul p (ratR.add (ratR.mul p r) (ratR.neg (ratR.mul q q)))) := by
  have e : qf q (ratR.neg p) p q r = ratR.mul p (ratR.add (ratR.mul p r) (ratR.neg (ratR.mul q q))) := by
    unfold qf; lib_ring
  rw [e] at h; exact h

end ApproxCS

#print axioms ApproxCS.nn2
#print axioms ApproxCS.nnle
#print axioms ApproxCS.diag
#print axioms ApproxCS.cross
#print axioms ApproxCS.form_approx
#print axioms ApproxCS.cs_approx
