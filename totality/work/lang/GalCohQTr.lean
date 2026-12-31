/-
  lang/GalCohQTr — LGL Shimura step E4 (the trace form of a quadratic extension). In R(√d) (lang/GalCohH90Q,
  lang/GalCohQAdd), with 2t = 1:
      Tr(t r, 0) = r                                       (the trace is onto R: Ĥ^0(Z/2, L) = 0)  (tr_surj)
      Tr(a · conj b) = 2(u u' − d v v')                                                            (tr_form)
      Tr(a · conj b) = Tr(b · conj a)                      (the trace form is symmetric)            (tr_sym)
  so the trace form (a, b) ↦ Tr(a conj b) is the symmetric bilinear form diag(2, −2d), non-degenerate when 2d is a unit.
    tr_surj, tr_form, tr_sym
  Lean 4 core plus lang/GalCohQAdd; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohQAdd

namespace GalCohQTr

open DetChain LibRing GalCohH90Q GalCohQAdd

section
variable {R : Type} (K : CRing R)

/-- **the trace is onto R when 2 is invertible.** -/
theorem tr_surj (r t : R) (ht : K.mul (K.add K.one K.one) t = K.one) : qtr K (K.mul t r, K.zero) = r := by
  show K.add (K.mul t r) (K.mul t r) = r
  have e : K.add (K.mul t r) (K.mul t r) = K.mul (K.mul (K.add K.one K.one) t) r := by lib_ring
  rw [e, ht]
  lib_ring

/-- **Tr(a conj b) = 2(u u' − d v v').** -/
theorem tr_form (d u v u' v' : R) :
    qtr K (qmul K d (u, v) (qconj K (u', v'))) = K.add (K.add (K.mul u u') (K.neg (K.mul d (K.mul v v'))))
      (K.add (K.mul u u') (K.neg (K.mul d (K.mul v v')))) := by
  show K.add (K.add (K.mul u u') (K.mul d (K.mul v (K.neg v')))) (K.add (K.mul u u') (K.mul d (K.mul v (K.neg v'))))
    = K.add (K.add (K.mul u u') (K.neg (K.mul d (K.mul v v')))) (K.add (K.mul u u') (K.neg (K.mul d (K.mul v v'))))
  lib_ring

/-- **the trace form is symmetric.** -/
theorem tr_sym (d u v u' v' : R) :
    qtr K (qmul K d (u, v) (qconj K (u', v'))) = qtr K (qmul K d (u', v') (qconj K (u, v))) := by
  rw [tr_form K d u v u' v', tr_form K d u' v' u v]
  lib_ring

end

end GalCohQTr

#print axioms GalCohQTr.tr_surj
#print axioms GalCohQTr.tr_form
#print axioms GalCohQTr.tr_sym
