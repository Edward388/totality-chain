/-
  lib/PtFrobImage.lean — T46 shared library: over a perfect ring of characteristic p without zero divisors
  (1 ≠ 0), the image of the Frobenius on R[x] is exactly the kernel of the derivative.
    image_to     f' = 0 ⇒ ∃ q, f = q^p
    image_from   f = q^p ⇒ f' = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtSepUnit

namespace LibPtFrobImage
open DetChain LibRing LibPolyCRing LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (rt : R → R) (hrt : ∀ a, pw K (rt a) (k + 1) = a)
  (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hrt hp hc in
/-- **f' = 0 ⇒ f is a p-th power** (perfect R). -/
theorem image_to (hK : NoZD K) (h10 : K.one ≠ K.zero) (f : Pt K) (h : derT K f = (polyR K).zero) :
    ∃ q : Pt K, f = pw (polyR K) q (k + 1) :=
  LibPtPerfectPow.perfect_pow K k rt hrt hp hc hK h10 f h

include hc in
/-- **p-th powers have zero derivative.** -/
theorem image_from (f q : Pt K) (h : f = pw (polyR K) q (k + 1)) : derT K f = (polyR K).zero := by
  rw [h]; exact LibPtFrobDer.derT_frob K k hc q

end LibPtFrobImage

#print axioms LibPtFrobImage.image_to
#print axioms LibPtFrobImage.image_from
