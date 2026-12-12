/-
  lang/Ideal11 — T51 / G4 (b2), (E1b uniform) step (U2b), main case: **the norm form on the ideal
  I_c = {(α, β) ∈ O² : α ≡ c β (mod p)} is p times a unimodular Hermitian form**.  With β = x, α = c x + p y:
    ring_id   N(c x + p y) + N x = (N c + 1) N x + p·Tr(c̄ x̄ y)·… = (N c + 1) N x + p (Hi 0 c̄ 0)(x, y) + p² N y
    scaled    N c + 1 = p A  ⇒  N(c x + p y) + N x = p · Hi(A, c̄, p)(x, y),   and A p − N c̄ = 1
  so lang/HermFinal.final applies to Hi(A, c̄, p): I_c is isometric (after scaling by p) to Λ or to A.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HermFinal
import lib.IntRing

namespace Ideal11

open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add)

/-- the scalar p as an element of O. -/
def sc (p : Int) : Int × Int := (p, 0)

/-- N(c̄) = N(c). -/
theorem en_cj (c : Int × Int) : en (cj c) = en c :=
  show (c.1 + c.2) * (c.1 + c.2) + (c.1 + c.2) * (-c.2) + 3 * ((-c.2) * (-c.2))
    = c.1 * c.1 + c.1 * c.2 + 3 * (c.2 * c.2) by lib_int

/-- the ring identity behind U2b. -/
theorem ring_id (p : Int) (c x y : Int × Int) :
    en (add (ml c x) (ml (sc p) y)) + en x
      = (en c + 1) * en x + p * (tr (ml (cj x) (ml (cj c) y)) + p * en y) :=
  show ((c.1 * x.1 - 3 * (c.2 * x.2)) + (p * y.1 - 3 * (0 * y.2))) * ((c.1 * x.1 - 3 * (c.2 * x.2)) + (p * y.1 - 3 * (0 * y.2)))
      + ((c.1 * x.1 - 3 * (c.2 * x.2)) + (p * y.1 - 3 * (0 * y.2))) * ((c.1 * x.2 + c.2 * x.1 + c.2 * x.2) + (p * y.2 + 0 * y.1 + 0 * y.2))
      + 3 * (((c.1 * x.2 + c.2 * x.1 + c.2 * x.2) + (p * y.2 + 0 * y.1 + 0 * y.2)) * ((c.1 * x.2 + c.2 * x.1 + c.2 * x.2) + (p * y.2 + 0 * y.1 + 0 * y.2)))
      + (x.1 * x.1 + x.1 * x.2 + 3 * (x.2 * x.2))
    = ((c.1 * c.1 + c.1 * c.2 + 3 * (c.2 * c.2)) + 1) * (x.1 * x.1 + x.1 * x.2 + 3 * (x.2 * x.2))
      + p * (2 * ((x.1 + x.2) * ((c.1 + c.2) * y.1 - 3 * ((-c.2) * y.2)) - 3 * ((-x.2) * ((c.1 + c.2) * y.2 + (-c.2) * y.1 + (-c.2) * y.2)))
          + (((x.1 + x.2) * ((c.1 + c.2) * y.2 + (-c.2) * y.1 + (-c.2) * y.2) + (-x.2) * ((c.1 + c.2) * y.1 - 3 * ((-c.2) * y.2))
            + (-x.2) * ((c.1 + c.2) * y.2 + (-c.2) * y.1 + (-c.2) * y.2)))
        + p * (y.1 * y.1 + y.1 * y.2 + 3 * (y.2 * y.2))) by lib_int

/-- **N c + 1 = p A ⇒ the norm on I_c is p · Hi(A, c̄, p).** -/
theorem scaled (p A : Int) (c : Int × Int) (hA : en c + 1 = p * A) (x y : Int × Int) :
    en (add (ml c x) (ml (sc p) y)) + en x = p * Hi A (cj c) p x y := by
  rw [ring_id, hA]
  show p * A * en x + p * (tr (ml (cj x) (ml (cj c) y)) + p * en y)
    = p * (A * en x + tr (ml (cj x) (ml (cj c) y)) + p * en y)
  lib_int

/-- **the scaled form is unimodular: A p − N c̄ = 1.** -/
theorem unimod (p A : Int) (c : Int × Int) (hA : en c + 1 = p * A) : A * p - en (cj c) = 1 := by
  rw [en_cj]
  calc A * p - en c = (p * A) - en c := by lib_int
    _ = (en c + 1) - en c := by rw [hA]
    _ = 1 := by lib_int

/-- N(x y) = N x · N y (HermRed.ml). -/
theorem en_ml (x y : Int × Int) : en (ml x y) = en x * en y :=
  show (x.1 * y.1 - 3 * (x.2 * y.2)) * (x.1 * y.1 - 3 * (x.2 * y.2))
      + (x.1 * y.1 - 3 * (x.2 * y.2)) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
      + 3 * ((x.1 * y.2 + x.2 * y.1 + x.2 * y.2) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2))
    = (x.1 * x.1 + x.1 * x.2 + 3 * (x.2 * x.2)) * (y.1 * y.1 + y.1 * y.2 + 3 * (y.2 * y.2)) by lib_int

/-- **the split-prime ideals πO ⊕ π̄O: N(πx) + N(π̄y) = N π · (N x + N y)** (so with N π = p: p times Λ's form). -/
theorem pi_form (pi x y : Int × Int) : en (ml pi x) + en (ml (cj pi) y) = en pi * (en x + en y) := by
  rw [en_ml, en_ml, en_cj]
  lib_int

end Ideal11

#print axioms Ideal11.sc
#print axioms Ideal11.en_cj
#print axioms Ideal11.ring_id
#print axioms Ideal11.scaled
#print axioms Ideal11.unimod
#print axioms Ideal11.en_ml
#print axioms Ideal11.pi_form
