/-
  lib/LinCoeffOps.lean — T46 shared library, cycle 610 (G340, G341, G342): operations on the x coefficient of local factors.

  Any commutative ring (CharLin.lin_coeff):
    lin_pow    any n: ∃ Q, det(I − xM^k) = 1 − x tr M^k + x²Q;  for 2×2, tr M^k = s_k (Trace2)
    lin_kron   any n, m: ∃ Q, det(I − x(A⊗B)) = 1 − x trA·trB + x²Q
    lin_dsum   any n, m: ∃ Q, det(I − x(A⊕B)) = 1 − x(trA + trB) + x²Q      (additivity of the x coefficient)
  Lean 4 core only, no axioms.
-/
import lib.Sym2FourPow

namespace LibLinCoeffOps
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum LibKron LibKronDetGen LibCharLin

variable {R : Type} (K : CRing R) (x : R)

theorem lin_pow (n : Nat) (M : Nat → Nat → R) (k : Nat) :
    ∃ Q, det K n (imx K (mpow (toSemi K) n M k) x) = K.add (K.add K.one (K.neg (K.mul x (trace (toSemi K) n (mpow (toSemi K) n M k))))) (K.mul (K.mul x x) Q) :=
  lin_coeff K x n _

theorem lin_pow2 (M : Nat → Nat → R) (k : Nat) :
    ∃ Q, det K 2 (imx K (mpow (toSemi K) 2 M k) x)
      = K.add (K.add K.one (K.neg (K.mul x (LibPsum2.s K (K.add (M 0 0) (M 1 1)) (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) k)))) (K.mul (K.mul x x) Q) := by
  obtain ⟨Q, h⟩ := lin_pow K x 2 M k
  exact ⟨Q, by rw [h, LibTrace2.tr_pow]⟩

theorem lin_kron (n' m' : Nat) (A B : Nat → Nat → R) :
    ∃ Q, det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K A B)) x)
      = K.add (K.add K.one (K.neg (K.mul x (K.mul (trace (toSemi K) (n' + 1) A) (trace (toSemi K) (m' + 1) B))))) (K.mul (K.mul x x) Q) := by
  obtain ⟨Q, h⟩ := lin_coeff K x _ (fl (m' + 1) (kron K A B))
  exact ⟨Q, by rw [h, LibSU2Trace.tr_kron_flat]⟩

theorem lin_dsum (n m : Nat) (A B : Nat → Nat → R) :
    ∃ Q, det K (n + m) (imx K (dsum K A B n) x)
      = K.add (K.add K.one (K.neg (K.mul x (K.add (trace (toSemi K) n A) (trace (toSemi K) m B))))) (K.mul (K.mul x x) Q) := by
  obtain ⟨Q1, h1⟩ := lin_coeff K x n A
  obtain ⟨Q2, h2⟩ := lin_coeff K x m B
  rw [det_dsum_euler, h1, h2]
  generalize trace (toSemi K) n A = a; generalize trace (toSemi K) m B = b
  exact ⟨K.add (K.add (K.add Q1 Q2) (K.mul a b)) (K.add (K.add (K.neg (K.mul x (K.mul a Q2))) (K.neg (K.mul x (K.mul b Q1)))) (K.mul (K.mul x x) (K.mul Q1 Q2))), by lib_ring⟩

end LibLinCoeffOps

#print axioms LibLinCoeffOps.lin_pow2
#print axioms LibLinCoeffOps.lin_kron
#print axioms LibLinCoeffOps.lin_dsum

#print axioms LibLinCoeffOps.lin_pow
