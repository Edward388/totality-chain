/-
  ns/WeightH2.lean — T37 cycle 1065 (goal G656b, piece iv-a): weights for the H² force bound, over an ordered field.
    dot_le_3nrm   |k|² ≤ 3|k|_∞²   (integer modes cast into the ring)
  With NormCompare.nrm_le_dot (|k|_∞² ≤ |k|²) this sandwiches the Euclidean weight; next: Σ_p |k_p|_∞^{−6}|k_p|² ≤ 3·135.

  Lean 4 core plus ns/NormCompare (kvec, sq_castZ, mx_cases), ns/LatticeBound, ns/EnstLocal (sq_mono).
-/
import ns.NormCompare
import ns.LatticeBound
import ns.EnstLocal

namespace WeightH2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin NormCompare ModeCount CubeCount
  LatticeSum LatticeBound

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sq_le_mx (x y : Nat) : Le K O.toCone (K.mul (castN K x) (castN K x)) (K.mul (castN K (mx x y)) (castN K (mx x y))) :=
  EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _)
    (RatModel.cast_mono K O.toCone _ _ (le_mx_left x y))

theorem sq_le_mx' (x y : Nat) : Le K O.toCone (K.mul (castN K y) (castN K y)) (K.mul (castN K (mx x y)) (castN K (mx x y))) :=
  EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _)
    (RatModel.cast_mono K O.toCone _ _ (le_mx_right x y))

/-- |k|² ≤ 3|k|_∞² -/
theorem dot_le_3nrm (k : Mode) :
    Le K O.toCone (dot3 K (kvec K k) (kvec K k))
      (K.add (K.add (K.mul (castN K (nrm k)) (castN K (nrm k))) (K.mul (castN K (nrm k)) (castN K (nrm k))))
        (K.mul (castN K (nrm k)) (castN K (nrm k)))) := by
  show Le K O.toCone (K.add (K.add (K.mul (castZ K k.1) (castZ K k.1)) (K.mul (castZ K k.2.1) (castZ K k.2.1)))
    (K.mul (castZ K k.2.2) (castZ K k.2.2))) _
  rw [sq_castZ, sq_castZ, sq_castZ]
  have hn : nrm k = mx k.1.natAbs (mx k.2.1.natAbs k.2.2.natAbs) := rfl
  rw [hn]
  have a1 := sq_le_mx K O k.1.natAbs (mx k.2.1.natAbs k.2.2.natAbs)
  have a2 := le_trans' K O.toCone _ _ _ (sq_le_mx K O k.2.1.natAbs k.2.2.natAbs) (sq_le_mx' K O k.1.natAbs _)
  have a3 := le_trans' K O.toCone _ _ _ (sq_le_mx' K O k.2.1.natAbs k.2.2.natAbs) (sq_le_mx' K O k.1.natAbs _)
  exact le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ a1 a2) a3

end Gen

end WeightH2

#print axioms WeightH2.sq_le_mx
#print axioms WeightH2.sq_le_mx'
#print axioms WeightH2.dot_le_3nrm
