/-
  lib/WVarO.lean — T46 shared library: the weighted variance inequality in ORing form.

    wvar_O   weights w_i ≥ 0:  (Σ w_i x_i)² ≤ (Σ w_i)(Σ w_i x_i²)
             (LibCheb.variance through the ORing bridge LibORB.posOf / toO; l is a list of (w_i, x_i))
  Lean 4 core only, no axioms.
-/
import lib.Chebyshev
import lib.ORingBridge

namespace LibWVarO
open DetChain LibRing LibCS LibCheb

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem wvar_O (l : List (R × R)) (hw : ∀ p, p ∈ l → O.le K.zero p.1) :
    O.le (K.mul (sF K (diag l)) (sF K (diag l))) (K.mul (sZ K (diag l)) (sH K (diag l))) :=
  LibORB.toO K O (variance K (LibORB.posOf K O) l hw)

end LibWVarO

#print axioms LibWVarO.wvar_O
