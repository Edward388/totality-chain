/-
  lib/E2KronCor.lean — T46 shared library, cycle 732 (G623–G625): corollaries of the exact e2 Kronecker formula.

    e2_kron3     (A⊗B)⊗C: e2 = (ab)² e_C + c² E_AB − 2 E_AB e_C,  E_AB = a² e_B + b² e_A − 2 e_A e_B   (a = trA …)
    sq_C2        (m+1)² = (m+1) + 2·C(m+1, 2)   (Nat)
    e2_kron_id   e2(A ⊗ I_m) = C(m,2)·(trA)² + m·e2(A)
    e2_kron_self e2(A ⊗ A) = 2(trA)² e2(A) − 2 e2(A)²
  Lean 4 core only, no axioms.
-/
import lib.E2KronFinal

namespace LibE2KronCor
open DetChain LibRing LibSum LibE2KronFinal

variable {R : Type} (K : CRing R)

/-- **e2 of a triple Kronecker product.** -/
theorem e2_kron3 (n' m' p' : Nat) (A B C : Nat → Nat → R) :
    LibCharQuad.e2 K ((p' + 1) * ((m' + 1) * (n' + 1))) (LibKronDetGen.fl (p' + 1) (LibKron.kron K (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B)) C))
      = K.add (K.add (K.mul (K.mul (K.mul (Tr K (n' + 1) A) (Tr K (m' + 1) B)) (K.mul (Tr K (n' + 1) A) (Tr K (m' + 1) B))) (LibCharQuad.e2 K (p' + 1) C))
                     (K.mul (K.mul (Tr K (p' + 1) C) (Tr K (p' + 1) C))
                       (K.add (K.add (K.mul (K.mul (Tr K (n' + 1) A) (Tr K (n' + 1) A)) (LibCharQuad.e2 K (m' + 1) B))
                                     (K.mul (K.mul (Tr K (m' + 1) B) (Tr K (m' + 1) B)) (LibCharQuad.e2 K (n' + 1) A)))
                              (K.neg (K.mul (K.add K.one K.one) (K.mul (LibCharQuad.e2 K (n' + 1) A) (LibCharQuad.e2 K (m' + 1) B)))))))
          (K.neg (K.mul (K.add K.one K.one)
            (K.mul (K.add (K.add (K.mul (K.mul (Tr K (n' + 1) A) (Tr K (n' + 1) A)) (LibCharQuad.e2 K (m' + 1) B))
                                 (K.mul (K.mul (Tr K (m' + 1) B) (Tr K (m' + 1) B)) (LibCharQuad.e2 K (n' + 1) A)))
                          (K.neg (K.mul (K.add K.one K.one) (K.mul (LibCharQuad.e2 K (n' + 1) A) (LibCharQuad.e2 K (m' + 1) B)))))
                   (LibCharQuad.e2 K (p' + 1) C)))) := by
  rw [e2_kron K ((m' + 1) * (n' + 1)) p', e2_kron K (n' + 1) m']
  have htr : Tr K ((m' + 1) * (n' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B)) = K.mul (Tr K (n' + 1) A) (Tr K (m' + 1) B) :=
    LibSU2Trace.tr_kron_flat K n' m' A B
  rw [htr]

theorem sq_C2 : ∀ m : Nat, (m + 1) * (m + 1) = (m + 1) + 2 * LibBinom.C (m + 1) 2
  | 0 => rfl
  | m + 1 => by
    show (m + 2) * (m + 2) = (m + 2) + 2 * (LibBinom.C (m + 1) 1 + LibBinom.C (m + 1) 2)
    have h1 : LibBinom.C (m + 1) 1 = m + 1 := by
      have : ∀ k, LibBinom.C (k + 1) 1 = k + 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => show LibBinom.C (k + 1) 0 + LibBinom.C (k + 1) 1 = k + 2; rw [ih, LibBinom.C_zero_right]; lib_nat
      exact this m
    have ih := sq_C2 m
    rw [h1]
    have : (m + 2) * (m + 2) = (m + 1) * (m + 1) + 2 * (m + 1) + 1 := by lib_nat
    rw [this, ih]; lib_nat

/-- **e2(A ⊗ I_m) = C(m,2)(trA)² + m·e2(A).** -/
theorem e2_kron_id (n m' : Nat) (A : Nat → Nat → R) :
    LibCharQuad.e2 K ((m' + 1) * n) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A (LibDet.idM K)))
      = K.add (K.mul (castN K (LibBinom.C (m' + 1) 2)) (K.mul (Tr K n A) (Tr K n A))) (K.mul (castN K (m' + 1)) (LibCharQuad.e2 K n A)) := by
  rw [e2_kron]
  have hT : Tr K (m' + 1) (LibDet.idM K) = castN K (m' + 1) :=
    (sum_ext (toSemi K) _ _ (fun a => LibPrincMinor.idM_eq K a) _).trans (LibCircPow.sum_one K (m' + 1))
  have hE : LibCharQuad.e2 K (m' + 1) (LibDet.idM K) = castN K (LibBinom.C (m' + 1) 2) := by
    rw [← LibCharPolyC.c2, LibEsymMore.c_ident]
  rw [hT, hE]
  have hc : K.mul (castN K (m' + 1)) (castN K (m' + 1)) = K.add (castN K (m' + 1)) (K.mul (K.add K.one K.one) (castN K (LibBinom.C (m' + 1) 2))) := by
    rw [← LibFrob.castN_mul, sq_C2, LibBinom.castN_add, LibFrob.castN_mul]
    generalize castN K (m' + 1) = mm; generalize castN K (LibBinom.C (m' + 1) 2) = cc; lib_ring
  rw [hc]
  generalize castN K (m' + 1) = mm; generalize castN K (LibBinom.C (m' + 1) 2) = cc; generalize Tr K n A = a; generalize LibCharQuad.e2 K n A = e
  lib_ring

/-- **e2(A ⊗ A) = 2(trA)² e2(A) − 2 e2(A)².** -/
theorem e2_kron_self (n' : Nat) (A : Nat → Nat → R) :
    LibCharQuad.e2 K ((n' + 1) * (n' + 1)) (LibKronDetGen.fl (n' + 1) (LibKron.kron K A A))
      = K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (Tr K (n' + 1) A) (Tr K (n' + 1) A)) (LibCharQuad.e2 K (n' + 1) A)))
          (K.neg (K.mul (K.add K.one K.one) (K.mul (LibCharQuad.e2 K (n' + 1) A) (LibCharQuad.e2 K (n' + 1) A)))) := by
  rw [e2_kron]
  generalize Tr K (n' + 1) A = a; generalize LibCharQuad.e2 K (n' + 1) A = e; lib_ring

end LibE2KronCor

#print axioms LibE2KronCor.e2_kron3
#print axioms LibE2KronCor.e2_kron_id
#print axioms LibE2KronCor.e2_kron_self

#print axioms LibE2KronCor.sq_C2
