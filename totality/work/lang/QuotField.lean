/-
  lang/QuotField — the Trager quotient K[y]/(G) of lang/PolQuotZ is a field when G is irreducible (LGL P2d-0, T4,
  Tr19). The quotient of lang/PolQuotZ (over a ring with a zero test) and that of lang/PolQuot (over a field) use
  the same remainder (MonicDiv.divM), the same operations and the same zero test (the reduced list is empty), so
  the inverse of lang/ResField transfers without change:
      G irreducible  ⇒  (PolQuotZ.qRing K F.Z h, QuotZT.qTestZ) is a ResEuclid.FieldT.          (quotField)
    quotField, quotField_Z
  Lean 4 core plus lang/ResField and lang/QuotZT; no axioms.
-/
import lang.ResField
import lang.QuotZT

namespace QuotField

open ResEuclid (FieldT)

/-- **K[y]/(G) with the zero test of lang/QuotZT is a field for irreducible G.** -/
def quotField {R : Type} (K : DetChain.CRing R) (F : FieldT K) (h : List R) (hI : ResField.Irr K F h) :
    FieldT (PolQuotZ.qRing K F.Z h) where
  Z := QuotZT.qTestZ K F.Z h
  inv := ResField.qInv K F h
  inv_mul := fun q hq => ResField.qinv_mul K F h hI q hq

/-- its zero test is the one used by the Trager norm. -/
theorem quotField_Z {R : Type} (K : DetChain.CRing R) (F : FieldT K) (h : List R) (hI : ResField.Irr K F h) :
    (quotField K F h hI).Z = QuotZT.qTestZ K F.Z h := rfl

end QuotField

#print axioms QuotField.quotField
#print axioms QuotField.quotField_Z
