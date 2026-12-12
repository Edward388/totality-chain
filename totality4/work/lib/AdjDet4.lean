/-
  lib/AdjDet4.lean — T46 shared library, cycle 645 (G436): det(adj M) = (det M)³ (4×4).

    adj4_c4   c₄(adj M) = d³        (top coefficient of the contragredient local factor)
  Lean 4 core only, no axioms. (Degree-12 expansion, checked on Kamiak.)
-/
import lib.AdjDual4

namespace LibAdjDet4
open DetChain LibRing LibSum LibSemi LibMat LibCharPolyC LibAdjDual4

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem adj4_c4 : c K 4 4 (adj4 K M) = K.mul (K.mul (LibDet.det K 4 M) (LibDet.det K 4 M)) (LibDet.det K 4 M) := by
  rw [cn, LibDet4.det_four, LibDet4.det_four]
  unfold LibDet4.det4f
  dsimp only [adj4, Nat.beq, cond]
  lib_ring

end LibAdjDet4

#print axioms LibAdjDet4.adj4_c4
