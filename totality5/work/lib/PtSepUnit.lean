/-
  lib/PtSepUnit.lean — T46 shared library: a square-free certificate u f + v f' = 1 together with f' = 0 makes f a
  unit; so in characteristic p a non-unit p-th power or polynomial in x^p has no such certificate.
    sep_unit         u f + v f' = 1, f' = 0 ⇒ u f = 1
    no_cert_pow      castN p = 0, u q^p + v (q^p)' = 1 ⇒ u q^p = 1
    no_cert_comp     castN p = 0, f = g(x^p), u f + v f' = 1 ⇒ u f = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFpPow

namespace LibPtSepUnit
open DetChain LibRing LibPolyCRing LibPolyEv LibPtComp LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem sep_unit (u v f : Pt K) (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v (derT K f)) = (polyR K).one)
    (h : derT K f = (polyR K).zero) : (polyR K).mul u f = (polyR K).one := by
  rw [h] at e; rw [← e]; generalize (polyR K).mul u f = w; lib_ring

theorem no_cert_pow (k : Nat) (hc : castN K (k + 1) = K.zero) (u v q : Pt K)
    (e : (polyR K).add ((polyR K).mul u (pw (polyR K) q (k + 1)))
      ((polyR K).mul v (derT K (pw (polyR K) q (k + 1)))) = (polyR K).one) :
    (polyR K).mul u (pw (polyR K) q (k + 1)) = (polyR K).one :=
  sep_unit K u v _ e (LibPtFrobDer.derT_frob K k hc q)

theorem no_cert_comp (k : Nat) (hc : castN K (k + 1) = K.zero) (u v f g : Pt K)
    (hf : f = compT K (pw (polyR K) (Xp K) (k + 1)) g)
    (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v (derT K f)) = (polyR K).one) :
    (polyR K).mul u f = (polyR K).one :=
  sep_unit K u v f e (LibPtDerKer.derker_from K k hc f g hf)

end LibPtSepUnit

#print axioms LibPtSepUnit.sep_unit
#print axioms LibPtSepUnit.no_cert_pow
#print axioms LibPtSepUnit.no_cert_comp
