/-
  lib/CycDet.lean — T46 shared library, cycle 622 (G388): local factor of the cyclic permutation matrix.

  Any commutative ring, C_n = cyclic permutation matrix (C i j = [j = i + 1 mod n]):
    cyc_two, cyc_three, cyc_four    det(I − x C_n) = 1 − x^n  (n = 2, 3, 4)
  (Representation of the cyclic group = local factor of the regular representation; permutation-representation version of Artin L.)
  Lean 4 core only, no axioms.
-/
import lib.OrbitCount

namespace LibCycDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (x : R)

def cyc (n : Nat) : Nat → Nat → R := fun i j => idM K (cond (Nat.beq (i + 1) n) 0 (i + 1)) j

theorem cyc_two : det K 2 (imx K (cyc K 2) x) = K.add K.one (K.neg (K.mul x x)) := by
  rw [det_two]
  unfold det2 imx cyc
  dsimp only [Nat.beq, cond]
  try rw [show idM K (0) 0 = K.one from rfl]
  try rw [show idM K (0) 1 = K.zero from rfl]
  try rw [show idM K (0) 2 = K.zero from rfl]
  try rw [show idM K (0) 3 = K.zero from rfl]
  try rw [show idM K (1) 0 = K.zero from rfl]
  try rw [show idM K (1) 1 = K.one from rfl]
  try rw [show idM K (1) 2 = K.zero from rfl]
  try rw [show idM K (1) 3 = K.zero from rfl]
  try rw [show idM K (2) 0 = K.zero from rfl]
  try rw [show idM K (2) 1 = K.zero from rfl]
  try rw [show idM K (2) 2 = K.one from rfl]
  try rw [show idM K (2) 3 = K.zero from rfl]
  try rw [show idM K (3) 0 = K.zero from rfl]
  try rw [show idM K (3) 1 = K.zero from rfl]
  try rw [show idM K (3) 2 = K.zero from rfl]
  try rw [show idM K (3) 3 = K.one from rfl]
  try rw [show idM K (0 + 1) 0 = K.zero from rfl]
  try rw [show idM K (0 + 1) 1 = K.one from rfl]
  try rw [show idM K (0 + 1) 2 = K.zero from rfl]
  try rw [show idM K (0 + 1) 3 = K.zero from rfl]
  try rw [show idM K (1 + 1) 0 = K.zero from rfl]
  try rw [show idM K (1 + 1) 1 = K.zero from rfl]
  try rw [show idM K (1 + 1) 2 = K.one from rfl]
  try rw [show idM K (1 + 1) 3 = K.zero from rfl]
  try rw [show idM K (2 + 1) 0 = K.zero from rfl]
  try rw [show idM K (2 + 1) 1 = K.zero from rfl]
  try rw [show idM K (2 + 1) 2 = K.zero from rfl]
  try rw [show idM K (2 + 1) 3 = K.one from rfl]
  lib_ring

theorem cyc_three : det K 3 (imx K (cyc K 3) x) = K.add K.one (K.neg (K.mul (K.mul x x) x)) := by
  rw [LibDet3.det_three]
  unfold LibDet3.sarrus imx cyc
  dsimp only [Nat.beq, cond]
  try rw [show idM K (0) 0 = K.one from rfl]
  try rw [show idM K (0) 1 = K.zero from rfl]
  try rw [show idM K (0) 2 = K.zero from rfl]
  try rw [show idM K (0) 3 = K.zero from rfl]
  try rw [show idM K (1) 0 = K.zero from rfl]
  try rw [show idM K (1) 1 = K.one from rfl]
  try rw [show idM K (1) 2 = K.zero from rfl]
  try rw [show idM K (1) 3 = K.zero from rfl]
  try rw [show idM K (2) 0 = K.zero from rfl]
  try rw [show idM K (2) 1 = K.zero from rfl]
  try rw [show idM K (2) 2 = K.one from rfl]
  try rw [show idM K (2) 3 = K.zero from rfl]
  try rw [show idM K (3) 0 = K.zero from rfl]
  try rw [show idM K (3) 1 = K.zero from rfl]
  try rw [show idM K (3) 2 = K.zero from rfl]
  try rw [show idM K (3) 3 = K.one from rfl]
  try rw [show idM K (0 + 1) 0 = K.zero from rfl]
  try rw [show idM K (0 + 1) 1 = K.one from rfl]
  try rw [show idM K (0 + 1) 2 = K.zero from rfl]
  try rw [show idM K (0 + 1) 3 = K.zero from rfl]
  try rw [show idM K (1 + 1) 0 = K.zero from rfl]
  try rw [show idM K (1 + 1) 1 = K.zero from rfl]
  try rw [show idM K (1 + 1) 2 = K.one from rfl]
  try rw [show idM K (1 + 1) 3 = K.zero from rfl]
  try rw [show idM K (2 + 1) 0 = K.zero from rfl]
  try rw [show idM K (2 + 1) 1 = K.zero from rfl]
  try rw [show idM K (2 + 1) 2 = K.zero from rfl]
  try rw [show idM K (2 + 1) 3 = K.one from rfl]
  lib_ring

theorem cyc_four : det K 4 (imx K (cyc K 4) x) = K.add K.one (K.neg (K.mul (K.mul (K.mul x x) x) x)) := by
  rw [LibDet4.det_four]
  unfold LibDet4.det4f imx cyc
  dsimp only [Nat.beq, cond]
  try rw [show idM K (0) 0 = K.one from rfl]
  try rw [show idM K (0) 1 = K.zero from rfl]
  try rw [show idM K (0) 2 = K.zero from rfl]
  try rw [show idM K (0) 3 = K.zero from rfl]
  try rw [show idM K (1) 0 = K.zero from rfl]
  try rw [show idM K (1) 1 = K.one from rfl]
  try rw [show idM K (1) 2 = K.zero from rfl]
  try rw [show idM K (1) 3 = K.zero from rfl]
  try rw [show idM K (2) 0 = K.zero from rfl]
  try rw [show idM K (2) 1 = K.zero from rfl]
  try rw [show idM K (2) 2 = K.one from rfl]
  try rw [show idM K (2) 3 = K.zero from rfl]
  try rw [show idM K (3) 0 = K.zero from rfl]
  try rw [show idM K (3) 1 = K.zero from rfl]
  try rw [show idM K (3) 2 = K.zero from rfl]
  try rw [show idM K (3) 3 = K.one from rfl]
  try rw [show idM K (0 + 1) 0 = K.zero from rfl]
  try rw [show idM K (0 + 1) 1 = K.one from rfl]
  try rw [show idM K (0 + 1) 2 = K.zero from rfl]
  try rw [show idM K (0 + 1) 3 = K.zero from rfl]
  try rw [show idM K (1 + 1) 0 = K.zero from rfl]
  try rw [show idM K (1 + 1) 1 = K.zero from rfl]
  try rw [show idM K (1 + 1) 2 = K.one from rfl]
  try rw [show idM K (1 + 1) 3 = K.zero from rfl]
  try rw [show idM K (2 + 1) 0 = K.zero from rfl]
  try rw [show idM K (2 + 1) 1 = K.zero from rfl]
  try rw [show idM K (2 + 1) 2 = K.zero from rfl]
  try rw [show idM K (2 + 1) 3 = K.one from rfl]
  lib_ring

end LibCycDet

#print axioms LibCycDet.cyc_two
#print axioms LibCycDet.cyc_three
#print axioms LibCycDet.cyc_four
