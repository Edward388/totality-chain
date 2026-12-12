/-
  lib/Psum2Pair.lean — T46 shared library: Σ (x + y)² for a list of pairs (LibCS.sA/sB/sC notation).

    sS            Σ (x_i + y_i)²
    sS_eq         Σ (x + y)² = Σx² + Σy² + 2Σxy                  (any commutative ring)
    sS_le2        Σ (x + y)² ≤ 2 (Σx² + Σy²)                      (ordered ring)
    minkowski_sq  (Σ (x + y)² − Σx² − Σy²)² ≤ 4 Σx² Σy²          (squared Minkowski, ordered ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingCS
import lib.PsumCS

namespace LibPsum2Pair
open DetChain LibRing YMChain LibPascalLC LibCS

variable {R : Type} (K : CRing R) (O : ORing K)

def sS : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul (K.add p.1 p.2) (K.add p.1 p.2)) (sS l)

theorem sS_eq : ∀ l : List (R × R), sS K l = K.add (K.add (sA K l) (sB K l)) (K.add (sC K l) (sC K l))
  | [] => by show K.zero = K.add (K.add K.zero K.zero) (K.add K.zero K.zero); lib_ring
  | p :: l => by
    show K.add (K.mul (K.add p.1 p.2) (K.add p.1 p.2)) (sS K l) =
      K.add (K.add (K.add (K.mul p.1 p.1) (sA K l)) (K.add (K.mul p.2 p.2) (sB K l)))
        (K.add (K.add (K.mul p.1 p.2) (sC K l)) (K.add (K.mul p.1 p.2) (sC K l)))
    rw [sS_eq l]; lib_ring

theorem sC2_le : ∀ l : List (R × R), O.le (K.add (sC K l) (sC K l)) (K.add (sA K l) (sB K l))
  | [] => by
    show O.le (K.add K.zero K.zero) (K.add K.zero K.zero)
    exact O.le_refl _
  | p :: l => by
    have h1 := LibPsumCS.sq_nn_ K O (sub K p.1 p.2)
    have h2 := sC2_le l
    show O.le (K.add (K.add (K.mul p.1 p.2) (sC K l)) (K.add (K.mul p.1 p.2) (sC K l)))
      (K.add (K.add (K.mul p.1 p.1) (sA K l)) (K.add (K.mul p.2 p.2) (sB K l)))
    exact congr_le K O (by lib_ring) (by unfold sub; lib_ring)
      (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2) (O.le_refl (K.add (K.mul p.1 p.2) (K.mul p.1 p.2))))

theorem sS_le2 (l : List (R × R)) :
    O.le (sS K l) (K.add (K.add (sA K l) (sB K l)) (K.add (sA K l) (sB K l))) := by
  rw [sS_eq K l]
  exact O.add_le_add _ _ _ _ (O.le_refl _) (sC2_le K O l)

theorem minkowski_sq (l : List (R × R)) :
    O.le (K.mul (sub K (sS K l) (K.add (sA K l) (sB K l))) (sub K (sS K l) (K.add (sA K l) (sB K l))))
      (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (sA K l) (sB K l))) := by
  rw [sS_eq K l]
  have h := LibORCS.cs_O K O l
  have h4 := O.mul_le_mul_right _ _ _ h
    (congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _
      (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) (LibLCHeat.zero_le_one K O))
      (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) (LibLCHeat.zero_le_one K O))))
  exact congr_le K O (by unfold sub; lib_ring) (by lib_ring) h4

end LibPsum2Pair

#print axioms LibPsum2Pair.sS_eq
#print axioms LibPsum2Pair.sC2_le
#print axioms LibPsum2Pair.sS_le2
#print axioms LibPsum2Pair.minkowski_sq
