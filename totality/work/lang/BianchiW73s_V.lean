/-
  lang/BianchiW73s_V — the kernel vector V of the relation matrix of BianchiW73s (certgen2.py).
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.ColCert2

namespace BianchiW73s

open DetChain DetN DetTri

set_option maxRecDepth 100000

def V : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, (-3 : Int), (-2 : Int), 0, 0, (-1 : Int), (-1 : Int), 0, (-2 : Int), (-2 : Int), 0, (-3 : Int), 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1 : Int), (-3 : Int), (-3 : Int), 2, 0, (-2 : Int), 0, 0, 2, 0, 0, 0, (-2 : Int), 2, 2, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, (-1 : Int), 1, 3, 1, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, (-2 : Int), 0, 0, 0, (-1 : Int), (-1 : Int), 0, (-2 : Int), (-2 : Int), 0, 0, 0, (-2 : Int), 0, 1, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, (-2 : Int), 0, (-1 : Int), 0, 0, 0, 0, (-3 : Int), 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 2, 2, 2, 0, 2, 1, 0, 0, 0, 0, 1, 1, (-1 : Int), 0, (-1 : Int), 2, 0, (-2 : Int), 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1 : Int), 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 1, 1, 2, 0, 0, (-2 : Int), (-2 : Int), (-3 : Int), 2, 0, 0, 0, (-1 : Int), 1, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, (-2 : Int), (-2 : Int), (-3 : Int), 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]

/-- V ≠ 0: V·V = 266. -/
theorem ker_ne : ColCert2.dot V V = 266 := rfl

end BianchiW73s

#print axioms BianchiW73s.ker_ne
