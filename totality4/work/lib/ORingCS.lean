/-
  lib/ORingCS.lean — T46 shared library, cycle 165: Cauchy–Schwarz in terms of an ORing order.

    cs_O       O.le ((Σ aᵢbᵢ)²) ((Σ aᵢ²)(Σ bᵢ²))      (LibCS.cauchy_schwarz via posOf)
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge

namespace LibORCS
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem cs_O (l : List (R × R)) : O.le (K.mul (sC K l) (sC K l)) (K.mul (sA K l) (sB K l)) :=
  LibORB.toO K O (cauchy_schwarz K (LibORB.posOf K O) l)

end LibORCS

#print axioms LibORCS.cs_O
