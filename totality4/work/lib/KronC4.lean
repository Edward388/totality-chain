/-
  lib/KronC4.lean — T46 shared library, cycle 648 (G444 = G418): x⁴ coefficient of a Kronecker product (24-multiple form).

  Any commutative ring, A (n'+1)², B (m'+1)², P_k = p_k(A)·p_k(B):
    p4_kron    p₄(A⊗B) = p₄(A)·p₄(B)
    c4_kron24  24c₄(A⊗B) = P₁⁴ − 6P₁²P₂ + 3P₂² + 8P₁P₃ − 6P₄
  Lean 4 core only, no axioms.
-/
import lib.PowRecover

namespace LibKronC4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibKron LibKronDetGen LibCharPolyC LibPowRecover

variable {R : Type} (K : CRing R) (n' m' : Nat) (A B : Nat → Nat → R)

theorem p4_kron : p4 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) = K.mul (p4 K (n' + 1) A) (p4 K (m' + 1) B) := by
  unfold p4
  have hX : ∀ (n : Nat) (X : Nat → Nat → R), trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n X X) (mmul (toSemi K) n X X))
      = trace (toSemi K) n (mpow (toSemi K) n X 4) :=
    fun n X => sum_ext_mem (toSemi K) _ _ _ (fun i hi => (quad_mpow K n X i i (LibBinom.mem_rng hi)).symm)
  rw [hX, hX, hX]
  exact LibKronPowFlat.tr_fl_pow K n' m' A B 4

theorem c4_kron24 :
    K.mul (k24 K) (c K 4 ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)))
      = let P1 := K.mul (p1 K (n' + 1) A) (p1 K (m' + 1) B); let P2 := K.mul (p2 K (n' + 1) A) (p2 K (m' + 1) B)
        let P3 := K.mul (p3 K (n' + 1) A) (p3 K (m' + 1) B); let P4 := K.mul (p4 K (n' + 1) A) (p4 K (m' + 1) B)
        K.add (K.add (K.add (K.add (K.mul (K.mul P1 P1) (K.mul P1 P1)) (K.neg (K.mul (K.mul (k2 K) (k3 K)) (K.mul (K.mul P1 P1) P2))))
          (K.mul (k3 K) (K.mul P2 P2))) (K.mul (K.mul (k2 K) (K.mul (k2 K) (k2 K))) (K.mul P1 P3))) (K.neg (K.mul (K.mul (k2 K) (k3 K)) P4)) := by
  rw [rec4, p4_kron]
  have h1 : p1 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) = K.mul (p1 K (n' + 1) A) (p1 K (m' + 1) B) :=
    LibSU2Trace.tr_kron_flat K n' m' A B
  have h2 : p2 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) = K.mul (p2 K (n' + 1) A) (p2 K (m' + 1) B) :=
    LibE2Kron.tr_sq_kron K n' m' A B
  have h3 : p3 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) = K.mul (p3 K (n' + 1) A) (p3 K (m' + 1) B) :=
    LibKronC3.tr_cube_kron K n' m' A B
  rw [h1, h2, h3]

end LibKronC4

#print axioms LibKronC4.p4_kron
#print axioms LibKronC4.c4_kron24
