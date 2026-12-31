/-
  lib/E4Tp.lean — T46 shared library, cycle 656 (G464): transpose invariance of the x⁴ coefficient (any n).

    m4_tp   m4(Mᵀ) = m4(M)          (principal 4×4 minors)
    e4_tp   e4(Mᵀ) = e4(M)          (E4Minors)
    c_tp4   c₄(Mᵀ) = c₄(M)
  Lean 4 core only, no axioms.
-/
import lib.E4Minors

namespace LibE4Tp
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibE4Rec LibPermRows LibPermRows4 LibE4Minors LibScaleTp

variable {R : Type} (K : CRing R)

theorem m4_tp (M : Nat → Nat → R) (r s u v : Nat) : m4 K (tp M) r s u v = m4 K M r s u v := by
  unfold m4 d4 d3 tp; dsimp only; lib_ring

theorem e4_tp (n : Nat) (M : Nat → Nat → R) : e4 K n (tp M) = e4 K n M := by
  rw [e4_minors, e4_minors]; unfold S4m
  apply sum_ext (toSemi K); intro r; apply sum_ext (toSemi K); intro s
  apply sum_ext (toSemi K); intro u; apply sum_ext (toSemi K); intro v
  rw [m4_tp]

theorem c_tp4 (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K 4 n (tp M) = LibCharPolyC.c K 4 n M := by
  rw [c4_e4, c4_e4, e4_tp]

end LibE4Tp

#print axioms LibE4Tp.e4_tp
#print axioms LibE4Tp.c_tp4

#print axioms LibE4Tp.m4_tp
