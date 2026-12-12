/-
  lib/ConjPoly.lean — T46 shared library: the conjugate polynomial P_c = Π_(j<e) (x − c^(p^j)):
    conjP c e        prodLin (conjL c e)
    monic_conjP      monic of degree e (1 ≠ 0)
    root_conjP       c is a root (e ≥ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtProdRot

namespace LibConjPoly
open DetChain LibRing LibPolyCRing LibPtRoots LibPtMonicProd LibConjList

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

def conjP (c : R) (e : Nat) : LibPolyCRing.Pt K := prodLin K (conjL K k c e)

theorem monic_conjP (h10 : K.one ≠ K.zero) (c : R) (e : Nat) : Monic K e (conjP K k c e) := by
  have h := monic_prodLin K h10 (conjL K k c e)
  rw [len_conjL] at h; exact h

theorem root_conjP (c : R) (e : Nat) : LibPolyEv.evP K c (conjP K k c (e + 1)) = K.zero :=
  evP_prodLin K (conjL K k c (e + 1)) c (List.Mem.head _)

end LibConjPoly

#print axioms LibConjPoly.monic_conjP
#print axioms LibConjPoly.root_conjP
