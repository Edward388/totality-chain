/-
  lib/WChebO.lean — T46 shared library: the weighted Chebyshev (one-dimensional FKG) inequality in ORing form.

    wcheb_O   l = [(w, f, g), …] similarly ordered with w ≥ 0 (LibCheb.Sim for the cone of O):
              (Σwf)(Σwg) ≤ (Σw)(Σwfg)
  Lean 4 core only, no axioms.
-/
import lib.Chebyshev
import lib.ORingBridge

namespace LibWChebO
open DetChain LibRing LibCS LibCheb

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem wcheb_O (l : List (Pt R)) (h : Sim K (LibORB.posOf K O) l) :
    O.le (K.mul (sF K l) (sG K l)) (K.mul (sZ K l) (sH K l)) :=
  LibORB.toO K O (chebyshev K (LibORB.posOf K O) l h)

end LibWChebO

#print axioms LibWChebO.wcheb_O
