/-
  lib/SU2Trace.lean — T46 shared library, cycle 564 (G262): trace of a tensor product = product of characters = Clebsch–Gordan sum.

  Any commutative ring, A any 2×2, t = tr A, d = det A, χ = SU2Char.chi t d:
    tr_kron_flat   tr fl(X⊗Y) = tr X · tr Y        (any X, Y; KronPowFlat.tr_fl + Kron.ptr_kron)
    tr_sym22_chi   tr(Sym²A⊗Sym²A) = χ₂χ₂ = d²χ₀ + dχ₂ + χ₄      (same form as the Sym22 blocks)
    tr_sym32_chi   tr(Sym³A⊗Sym²A) = χ₃χ₂ = d²χ₁ + dχ₃ + χ₅      (same form as the Sym32 blocks)
    tr_A_sym2_chi  tr(A⊗Sym²A) = χ₁χ₂ = dχ₁ + χ₃                  (CGGen2)
  Lean 4 core only, no axioms.
-/
import lib.SU2Char2

namespace LibSU2Trace
open DetChain LibRing LibSum LibSemi LibMat LibKron LibKronDetGen LibSU2Char LibSym2 LibSym3

variable {R : Type} (K : CRing R)

theorem tr_kron_flat (n' m' : Nat) (X Y : Nat → Nat → R) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K X Y)) = K.mul (trace (toSemi K) (n' + 1) X) (trace (toSemi K) (m' + 1) Y) := by
  rw [LibKronPowFlat.tr_fl, ptr_kron]

variable (A : Nat → Nat → R)

/-- **tr(Sym²A⊗Sym²A) = d²χ₀ + dχ₂ + χ₄.** -/
theorem tr_sym22_chi :
    trace (toSemi K) (3 * 3) (fl 3 (kron K (s2 K A) (s2 K A)))
      = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2 0 := by
  rw [tr_kron_flat K 2 2, LibSU2Char.tr_s2_chi]
  exact (cg_char K _ _ 2).1 0

/-- **tr(Sym³A⊗Sym²A) = d²χ₁ + dχ₃ + χ₅.** -/
theorem tr_sym32_chi :
    trace (toSemi K) (3 * 4) (fl 3 (kron K (s3 K A) (s2 K A)))
      = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2 1 := by
  rw [tr_kron_flat K 3 2, LibSU2Char.tr_s2_chi, LibSU2Char.tr_s3_chi]
  rw [← (cg_char K _ _ 2).1 1]
  generalize chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3 = a
  generalize chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2 = b
  lib_ring

/-- **tr(A⊗Sym²A) = dχ₁ + χ₃.** -/
theorem tr_A_sym2_chi :
    trace (toSemi K) (3 * 2) (fl 3 (kron K A (s2 K A)))
      = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 1 1 := by
  rw [tr_kron_flat K 1 2, LibSU2Char.tr_s2_chi, ← (cg_char K _ _ 1).1 1]
  rw [LibGL2Inv.tr2]
  show K.mul (K.add (A 0 0) (A 1 1)) _ = K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))) _
  generalize chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (1 + 1) = c
  lib_ring

end LibSU2Trace

#print axioms LibSU2Trace.tr_kron_flat
#print axioms LibSU2Trace.tr_sym22_chi
#print axioms LibSU2Trace.tr_sym32_chi
#print axioms LibSU2Trace.tr_A_sym2_chi
