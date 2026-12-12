/-
  T333 piece Mot92. found/Mot92 -- identities between polynomials in r variables over an
  algebraically closed field can be checked pointwise: if p and q have the same value at every
  point of F^r, then p = q (as elements of the tower, not only coefficientwise).

  d = p - q has value 0 everywhere. The zero test of the tower is exact (Mot89 isZ_exact): if it
  says d = 0 then p = q; otherwise d /= 0 and Mot89 nz_point gives a point with nonzero value.
    * poly_eqT.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot91

namespace Found.Mot92

open DetChain (neg_unique neg_neg')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef)
open Found.Mot88 (tow evT)
open Found.Mot89 (isZ_exact nz_point)

/-- Pointwise equal polynomials in r variables are equal. -/
theorem poly_eqT {R : Type} (F : Fld R)
    (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (r : Nat) (p q : (tow F r).T) (h : forall pt : List R, (evT F r pt).f p = (evT F r pt).f q) : p = q := by
  have hv : forall pt : List R, (evT F r pt).f ((tow F r).K.add p ((tow F r).K.neg q)) = F.zero := fun pt => by
    rw [(evT F r pt).add, (evT F r pt).neg, h pt]
    exact F.add_neg _
  cases e : (tow F r).Z.isZ ((tow F r).K.add p ((tow F r).K.neg q)) with
  | true =>
    have z := (tow F r).Z.sound _ e
    rw [neg_unique (tow F r).K _ _ z, neg_neg']
  | false =>
    have ⟨pt, hpt⟩ := nz_point F closed r _ (isZ_exact F r _ e)
    exact False.elim (hpt (hv pt))

end Found.Mot92

#print axioms Found.Mot92.poly_eqT
