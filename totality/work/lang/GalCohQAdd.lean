/-
  lang/GalCohQAdd — LGL Shimura step E4 (additive Hilbert 90 for a quadratic extension). In R(√d) (lang/GalCohH90Q)
  with trace Tr(u, v) = 2u and 2t = 1:
      Tr(a + b) = Tr a + Tr b,  Tr(conj a) = Tr a                                                   (tr_add, tr_conj)
      Tr a = 0   ⇒   a = b − conj(b)  with  b = (0, t v)                                           (add90)
  so trace-zero elements are additive coboundaries (H^1(Z/2, L) = 0 in the quadratic case, the explicit form of
  lang/GalCohAdd90).
    qadd, qsub, qtr, tr_add, tr_conj, add90
  Lean 4 core plus lang/GalCohH90Q; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohH90Q

namespace GalCohQAdd

open DetChain LibRing GalCohH90Q

section
variable {R : Type} (K : CRing R)

def qadd (a b : R × R) : R × R := (K.add a.1 b.1, K.add a.2 b.2)
def qsub (a b : R × R) : R × R := (K.add a.1 (K.neg b.1), K.add a.2 (K.neg b.2))
/-- Tr(u + v√d) = 2u. -/
def qtr (a : R × R) : R := K.add a.1 a.1

theorem tr_add (u v u' v' : R) : qtr K (qadd K (u, v) (u', v')) = K.add (qtr K (u, v)) (qtr K (u', v')) := by
  show K.add (K.add u u') (K.add u u') = K.add (K.add u u) (K.add u' u')
  lib_ring

theorem tr_conj (u v : R) : qtr K (qconj K (u, v)) = qtr K (u, v) := rfl

/-- **trace zero ⇒ a = b − conj b with b = (0, t v).** -/
theorem add90 (u v t : R) (ht : K.mul (K.add K.one K.one) t = K.one) (htr : qtr K (u, v) = K.zero) :
    qsub K (K.zero, K.mul t v) (qconj K (K.zero, K.mul t v)) = (u, v) := by
  have hu : u = K.zero := by
    have e : u = K.mul t (K.add u u) := by
      have e1 : K.mul t (K.add u u) = K.mul (K.mul (K.add K.one K.one) t) u := by lib_ring
      rw [e1, ht]
      lib_ring
    have htr' : K.add u u = K.zero := htr
    rw [e, htr']
    lib_ring
  have h1 : K.add K.zero (K.neg K.zero) = u := by
    rw [hu]
    lib_ring
  have h2 : K.add (K.mul t v) (K.neg (K.neg (K.mul t v))) = v := by
    have e2 : K.add (K.mul t v) (K.neg (K.neg (K.mul t v))) = K.mul (K.mul (K.add K.one K.one) t) v := by lib_ring
    rw [e2, ht]
    lib_ring
  show (K.add K.zero (K.neg K.zero), K.add (K.mul t v) (K.neg (K.neg (K.mul t v)))) = (u, v)
  rw [h1, h2]

end

end GalCohQAdd

#print axioms GalCohQAdd.qadd
#print axioms GalCohQAdd.qsub
#print axioms GalCohQAdd.qtr
#print axioms GalCohQAdd.tr_add
#print axioms GalCohQAdd.tr_conj
#print axioms GalCohQAdd.add90
