/-
  lib/NormUnit.lean — T46 shared library (G1628): units of R[x]/(G) are exactly the elements of unit norm;
  in ℤ[ζ_ℓ] (ℓ = n + 2, n ≥ 1) A is a unit iff N(A) = ±1.

    unit_norm      A·B = 1 ⇒ N(A)·N(B) = 1
    norm_unit_iff  (∃ B, A·B = 1) ↔ (∃ d, N(A)·d = 1)
    phi_unit_iff   ℤ[ζ_ℓ]: (∃ B, A·B = 1) ↔ N(A) = 1 ∨ N(A) = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormAdj
import lib.NormPhi

namespace LibNormUnit
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibQMono LibPhiRed LibQNorm LibNormAdj LibNormPhi

section Gen
variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

theorem unit_norm (hN : 1 ≤ N) (A B : TP R N) (h : (qR K N g hg).mul A B = (qR K N g hg).one) :
    K.mul (normQ K N g hg A) (normQ K N g hg B) = K.one := by
  rw [← norm_mul K N g hg hN, h, norm_one K N g hg hN]

/-- **A is a unit iff its norm is a unit.** -/
theorem norm_unit_iff (hN : 1 ≤ N) (A : TP R N) :
    (∃ B : TP R N, (qR K N g hg).mul A B = (qR K N g hg).one) ↔ (∃ d : R, K.mul (normQ K N g hg A) d = K.one) :=
  ⟨fun ⟨B, hB⟩ => ⟨normQ K N g hg B, unit_norm K N g hg hN A B hB⟩,
   fun ⟨d, hd⟩ => ⟨(qR K N g hg).mul (adjB K N g hg A) (mono K N 0 d), unit_of_norm K N g hg hN A d hd⟩⟩

end Gen

/-- **Units of ℤ[ζ_ℓ]: A is a unit iff N(A) = ±1.** -/
theorem phi_unit_iff (n : Nat) (hn : 1 ≤ n) (A : TP Int n) :
    (∃ B : TP Int n, (phiR n).mul A B = (phiR n).one) ↔ (nP n A = 1 ∨ nP n A = -1) :=
  ⟨fun ⟨B, hB⟩ => nP_unit n hn A B hB,
   fun h => (norm_unit_iff LibInt.intR n (phig n) (phig_supp n) hn A).2 ⟨nP n A, by
    cases h with
    | inl e => show LibInt.intR.mul (nP n A) (nP n A) = 1; rw [e]; rfl
    | inr e => show LibInt.intR.mul (nP n A) (nP n A) = 1; rw [e]; rfl⟩⟩

end LibNormUnit

#print axioms LibNormUnit.unit_norm
#print axioms LibNormUnit.norm_unit_iff
#print axioms LibNormUnit.phi_unit_iff
