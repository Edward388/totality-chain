/-
  lib/Tri2Satake.lean — T46 shared library, cycle 537 (G215, G216): Hecke/Satake form of an upper-triangular 2×2 (no diagonalizability hypothesis).

  Any commutative ring, A 2×2, A₁₀ = 0, a = A₀₀, d = A₁₁:
    det2_tri    det formula a·d − A₀₁A₁₀ = a·d
    s_tri       s_k(tr A, det A) = a^k + d^k           (Trace2.tr_pow + TriEuler.tri_psum)
    u_tri       u_k(tr A, det A) = h_k(a, d)            (HeckeDiag.u_hS)
  (PsumDiag2·HeckeDiag are the diagonalizable versions; in Borel form the same conclusion holds without similarity.)
  Lean 4 core only, no axioms.
-/
import lib.CGTri

namespace LibTri2Satake
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPow2 LibTridiagConst

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (h10 : A 1 0 = K.zero)

include h10 in
theorem det2_tri : K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))) = K.mul (A 0 0) (A 1 1) := by
  rw [h10]; lib_ring

include h10 in
/-- **s_k(tr A, det A) = a^k + d^k.** -/
theorem s_tri (k : Nat) :
    LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k
      = K.add (pw K (A 0 0) k) (pw K (A 1 1) k) := by
  rw [← LibTrace2.tr_pow, LibTriEuler.tri_psum K A k 2 (LibTriUnip.tri2 K A h10), sum_rng_succ, sum_rng_succ]
  show K.add (K.add K.zero (pw K (A 0 0) k)) (pw K (A 1 1) k) = _
  generalize pw K (A 0 0) k = p; generalize pw K (A 1 1) k = q
  lib_ring

include h10 in
/-- **u_k(tr A, det A) = h_k(a, d).** -/
theorem u_tri (k : Nat) :
    (uw K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k).1 = hS K (A 0 0) (A 1 1) k := by
  rw [det2_tri K A h10]; exact (LibHeckeDiag.u_hS K (A 0 0) (A 1 1) k).1

end LibTri2Satake

#print axioms LibTri2Satake.s_tri
#print axioms LibTri2Satake.u_tri

#print axioms LibTri2Satake.det2_tri
