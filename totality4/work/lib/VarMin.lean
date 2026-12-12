/-
  lib/VarMin.lean — T46 shared library: the mean minimizes the sum of squares (ordered ring, no sign conditions).

    var_min   for every c:  Σ_{i<j}(x_i − x_j)² ≤ n · Σ_i (x_i + c)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSqShift
import lib.PairSqBound
import lib.PsumPowMeanJ

namespace LibVarMin
open DetChain LibRing LibNewton YMChain LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem var_min (c : R) (l : List R) :
    O.le (pairSq K l) (K.mul (castN K l.length) (psum K (l.map (fun x => K.add x c)) 2)) := by
  have h := LibPairSqBound.pairSq_le K O (l.map (fun x => K.add x c))
  rw [LibPairSqShift.pairSq_shift K c l, LibPsumPowMeanJ.length_map_] at h
  exact h

end LibVarMin

#print axioms LibVarMin.var_min
