/-
  lib/PtInterpUnique.lean — T46 shared library: uniqueness of polynomial interpolation in the polynomial
  ring Pt K of lib/PolyCRing (no zero divisors, 1 ≠ 0, inverse on nonzero elements):
    interp_unique        deg f < |l|, f = y on the distinct points l  ⇒  f = interp y l
    interp_self          deg f < |l|  ⇒  interpolating the values of f on l gives back f
    interp_add           interpolation is additive in the data
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtLagrange
import lib.PtIdentity

namespace LibPtInterpUnique
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDivMonic
  LibPtSmallLen LibPtIdentity LibPtLagrange

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **Uniqueness of the interpolating polynomial.** -/
theorem interp_unique (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R)
    (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (y : R → R) (l : List R) (hd : Dist l)
    (f : Pt K) (hf : Small K l.length f) (hv : ∀ b, b ∈ l → evP K b f = y b) : f = interp K inv y l :=
  eq_of_agree K hK h10 f _ l hd (len_of_small K _ f hf) (len_of_small K _ _ (interp_small K h10 inv y l))
    (fun b hb => (hv b hb).trans (interp_val K hK h10 inv hinv y l hd b hb).symm)

theorem interp_self (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R)
    (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (l : List R) (hd : Dist l)
    (f : Pt K) (hf : Small K l.length f) : interp K inv (fun b => evP K b f) l = f :=
  (interp_unique K hK h10 inv hinv _ l hd f hf (fun _ _ => rfl)).symm

/-- **Interpolation is additive.** -/
theorem interp_add (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R)
    (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (y z : R → R) (l : List R) (hd : Dist l) :
    interp K inv (fun b => K.add (y b) (z b)) l = (polyR K).add (interp K inv y l) (interp K inv z l) :=
  (interp_unique K hK h10 inv hinv _ l hd _
    (small_add K _ _ _ (interp_small K h10 inv y l) (interp_small K h10 inv z l))
    (fun b hb => by rw [evP_add, interp_val K hK h10 inv hinv y l hd b hb, interp_val K hK h10 inv hinv z l hd b hb])).symm

end LibPtInterpUnique

#print axioms LibPtInterpUnique.interp_unique
#print axioms LibPtInterpUnique.interp_self
#print axioms LibPtInterpUnique.interp_add
