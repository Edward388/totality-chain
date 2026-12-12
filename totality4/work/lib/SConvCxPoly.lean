/-
  lib/SConvCxPoly.lean — T46 shared library: complex polynomials preserve limits (CxMetric.cxSp), 1 ≠ 0.
    hornerC cs z            c₀ + z(c₁ + z(c₂ + …)) with the complex operations of CxReal.cxR
    sconv_cx_horner         Z_n → z ⇒ p(Z_n) → p(z)
    sconv_cx_pow            Z_n → z ⇒ Z_n^k → z^k   (k-fold product)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvCx

namespace LibSConvCxPoly
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibMetricTop LibSeqCont LibCxReal LibCxMetric LibSConvCx

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def hornerC : List (Cx K P) → Cx K P → Cx K P
  | [], _ => (cxR K P F h10).zero
  | c :: cs, z => (cxR K P F h10).add c ((cxR K P F h10).mul z (hornerC cs z))

/-- **Complex polynomials preserve limits.** -/
theorem sconv_cx_horner {Z : Nat → Cx K P} {z : Cx K P} (hZ : SConv K P (cxSp K P F) Z z) :
    ∀ cs : List (Cx K P), SConv K P (cxSp K P F) (fun n => hornerC K P F h10 cs (Z n)) (hornerC K P F h10 cs z)
  | [] => sconv_const K P (cxSp K P F) _
  | c :: cs => sconv_cx_add K P F h10 (sconv_const K P (cxSp K P F) c) (sconv_cx_mul K P F h10 hZ (sconv_cx_horner hZ cs))

def powC (z : Cx K P) : Nat → Cx K P
  | 0 => (cxR K P F h10).one
  | k + 1 => (cxR K P F h10).mul (powC z k) z

theorem sconv_cx_pow {Z : Nat → Cx K P} {z : Cx K P} (hZ : SConv K P (cxSp K P F) Z z) :
    ∀ k, SConv K P (cxSp K P F) (fun n => powC K P F h10 (Z n) k) (powC K P F h10 z k)
  | 0 => sconv_const K P (cxSp K P F) _
  | k + 1 => sconv_cx_mul K P F h10 (sconv_cx_pow hZ k) hZ

end LibSConvCxPoly

#print axioms LibSConvCxPoly.sconv_cx_horner
#print axioms LibSConvCxPoly.sconv_cx_pow
