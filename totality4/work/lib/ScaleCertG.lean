/-
  lib/ScaleCertG.lean — T46 shared library: the scaled Handelman certificate and the [0, 1]^n Bernstein wrapper on the
  shallow normal form of lib/PolyNFast2 (for certificates with hundreds of monomials).

    scaledG, scaledG_sound, bern_unit_nG
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast2
import lib.BernNWrap

namespace LibScaleCertG
open DetChain LibRing YMChain LibBernInterval LibPolyN LibPolyNFast2 LibDegBound LibBernNWrap

def scaledG (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) : Bool :=
  handelG (.mul (.c (Int.ofNat (D + 1))) P) gs ts

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

include h10 in
theorem scaledG_sound (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) (h : scaledG D P gs ts = true)
    (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) := by
  have h1 : O.le K.zero (K.mul (castN K (D + 1)) (evalEN K env P)) := handelG_sound K O _ gs ts h env henv hg
  exact cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (castN_succ_ne K O h10 D) h1

include h10 in
/-- **Bernstein certificate on [0, 1]^n, shallow normal form.** -/
theorem bern_unit_nG (n D : Nat) (P : PEN) (ts : List (Nat × List Nat)) (h : scaledG D P (unitGens n) ts = true)
    (env : List R) (henv : EnvUnit K O env) : O.le K.zero (evalEN K env P) :=
  scaledG_sound K O h10 D P _ ts h env (unit_envNN K O env henv) (unit_gens K O n env henv)

end

end LibScaleCertG

#print axioms LibScaleCertG.scaledG_sound
#print axioms LibScaleCertG.bern_unit_nG
