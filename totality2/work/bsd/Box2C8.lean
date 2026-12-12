/-
  bsd/Box2C8.lean — T39 goal G906a4-3d2f-5c4, chunk 8 of the n = 2 box: for |u| = 1601…1619 and
  1 ≤ d ≤ 40, u(u² − 4d⁴) is 0 or a certified non-square (bsd/Box2Defs.allR, rfl).
  Lean 4 core plus bsd/Box2Defs.
-/
import bsd.Box2Defs

namespace Box2C8
open BoxN Box2Defs

set_option maxRecDepth 1000000 in
theorem chk : allR 2 40 1600 19 = true := rfl

end Box2C8

#print axioms Box2C8.chk
