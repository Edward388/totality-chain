/-
  lib/SelfConvNB1Cor.lean — T46 shared library (G1375): ratio form of SelfConvNB1.

  For a positive log-concave A and T = A ⋆ A:
    nb1_ratio   (n+2)² T_n T_(n+2) ≤ (n+1)(n+3) T_(n+1)²   (i.e. T_n/(n+1) is log-concave, division free)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvNB1

namespace LibSelfConvNB1Cor
open DetChain LibRing LibSum LibSemi YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cast_sq (n : Nat) :
    K.mul (castN K (n + 2)) (castN K (n + 2)) = K.add (K.mul (castN K (n + 1)) (castN K (n + 3))) K.one := by
  show K.mul (K.add K.one (castN K (n + 1))) (K.add K.one (castN K (n + 1)))
    = K.add (K.mul (castN K (n + 1)) (K.add K.one (K.add K.one (castN K (n + 1))))) K.one
  lib_ring

/-- **Ratio form**: (n+2)² T_n T_(n+2) ≤ (n+1)(n+3) T_(n+1)² for T = A ⋆ A, A positive log-concave. -/
theorem nb1_ratio (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 2))) (K.mul (LibNewton.cv K A A n) (LibNewton.cv K A A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 3))) (K.mul (LibNewton.cv K A A (n + 1)) (LibNewton.cv K A A (n + 1)))) := by
  have h := LibSelfConvNB1.nb1 K O A ha hla n
  rw [cast_sq K n] at h
  -- h : T² ≤ (c + 1)(T² − P), c = (n+1)(n+3), P = T_n T_(n+2); add (c+1) P − T² to both sides
  let c := K.mul (castN K (n + 1)) (castN K (n + 3))
  let T2 := K.mul (LibNewton.cv K A A (n + 1)) (LibNewton.cv K A A (n + 1))
  let P := K.mul (LibNewton.cv K A A n) (LibNewton.cv K A A (n + 2))
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl (sub K (K.mul (K.add c K.one) P) T2))
  rw [cast_sq K n]
  exact congr_le K O (by unfold sub; lib_ring) (by unfold sub; lib_ring) h2

end LibSelfConvNB1Cor

#print axioms LibSelfConvNB1Cor.cast_sq
#print axioms LibSelfConvNB1Cor.nb1_ratio
