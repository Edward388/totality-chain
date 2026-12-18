/-
  lib/EsymCauchy3.lean — T46 shared library: the Cauchy decomposition of Sym^3 and Lambda^3 of a tensor product
  A ⊗ B (Rankin–Selberg) on power-sum characters, cleared of denominators. With p_i = p_(ij) and
  sig L = p_j(L)^3 − p_(3j)(L) (three times the character of the Schur functor S_(2,1)):
    sym3_tensor  36 p_j(Sym^3(A ⊗ B)) = 6p_j(Sym^3 A) 6p_j(Sym^3 B) + 4 sig A sig B + 6p_j(Lambda^3 A) 6p_j(Lambda^3 B)
    alt3_tensor  36 p_j(Lambda^3(A ⊗ B)) = 6p_j(Sym^3 A) 6p_j(Lambda^3 B) + 4 sig A sig B + 6p_j(Lambda^3 A) 6p_j(Sym^3 B)
    sym3_gl2, alt3_gl2x2   the Lambda^3 terms vanish for two roots
    sig_two      sig [a, b] = 3 (ab)^j p_j[a, b]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymGirardRel
import lib.EsymAdamsGL2

namespace LibEsymCauchy3
open DetChain LibRing LibNewton LibEsymSymPow LibEsymAltK LibEsymAltKChar LibEsymCubeChar LibEsymProdL LibEsymSymDet
  LibEsymAdams

section
variable {V : Type} (K : CRing V)

theorem c3 : castN K 3 = (K.add K.one (K.add K.one (K.add K.one K.zero))) := rfl
theorem c6 : castN K 6 = (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) := rfl

/-- **Cauchy decomposition of Sym^3 of a tensor product.** -/
theorem sym3_tensor (A B : List V) (j : Nat) :
    K.mul (castN K 6) (K.mul (castN K 6) (pj K (symk K (prodList K A B) 3) j))
      = K.add (K.add (K.mul (K.mul (castN K 6) (pj K (symk K A 3) j)) (K.mul (castN K 6) (pj K (symk K B 3) j))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (K.add (K.mul (pj K A j) (K.mul (pj K A j) (pj K A j))) (K.neg (pj K A (j + j + j)))) (K.add (K.mul (pj K B j) (K.mul (pj K B j) (pj K B j))) (K.neg (pj K B (j + j + j)))))))
          (K.mul (K.mul (castN K 6) (pj K (altk K A 3) j)) (K.mul (castN K 6) (pj K (altk K B 3) j))) := by
  rw [sym3_char K (prodList K A B), sym3_char K A, sym3_char K B, alt3_char K A, alt3_char K B,
    pj_prod, pj_prod, pj_prod, c3, c6]
  lib_ring

/-- **Cauchy decomposition of Lambda^3 of a tensor product.** -/
theorem alt3_tensor (A B : List V) (j : Nat) :
    K.mul (castN K 6) (K.mul (castN K 6) (pj K (altk K (prodList K A B) 3) j))
      = K.add (K.add (K.mul (K.mul (castN K 6) (pj K (symk K A 3) j)) (K.mul (castN K 6) (pj K (altk K B 3) j))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (K.add (K.mul (pj K A j) (K.mul (pj K A j) (pj K A j))) (K.neg (pj K A (j + j + j)))) (K.add (K.mul (pj K B j) (K.mul (pj K B j) (pj K B j))) (K.neg (pj K B (j + j + j)))))))
          (K.mul (K.mul (castN K 6) (pj K (altk K A 3) j)) (K.mul (castN K 6) (pj K (symk K B 3) j))) := by
  rw [alt3_char K (prodList K A B), sym3_char K A, sym3_char K B, alt3_char K A, alt3_char K B,
    pj_prod, pj_prod, pj_prod, c3, c6]
  lib_ring

theorem alt3_zero (A : List V) (hA : ln A = 2) (j : Nat) : (K.mul (castN K 6) (pj K (altk K A 3) j)) = K.zero := by
  have h0 := LibEsymGirardRel.pj_altk_big K A j 0
  rw [hA] at h0
  rw [show pj K (altk K A 3) j = K.zero from h0]; lib_ring

theorem sym3_gl2 (A B : List V) (hA : ln A = 2) (j : Nat) :
    K.mul (castN K 6) (K.mul (castN K 6) (pj K (symk K (prodList K A B) 3) j)) = K.add (K.mul (K.mul (castN K 6) (pj K (symk K A 3) j)) (K.mul (castN K 6) (pj K (symk K B 3) j))) (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (K.add (K.mul (pj K A j) (K.mul (pj K A j) (pj K A j))) (K.neg (pj K A (j + j + j)))) (K.add (K.mul (pj K B j) (K.mul (pj K B j) (pj K B j))) (K.neg (pj K B (j + j + j)))))) := by
  rw [sym3_tensor, alt3_zero K A hA]; lib_ring

theorem alt3_gl2x2 (A B : List V) (hA : ln A = 2) (hB : ln B = 2) (j : Nat) :
    K.mul (castN K 6) (K.mul (castN K 6) (pj K (altk K (prodList K A B) 3) j)) = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (K.add (K.mul (pj K A j) (K.mul (pj K A j) (pj K A j))) (K.neg (pj K A (j + j + j)))) (K.add (K.mul (pj K B j) (K.mul (pj K B j) (pj K B j))) (K.neg (pj K B (j + j + j))))) := by
  rw [alt3_tensor, alt3_zero K A hA, alt3_zero K B hB]; lib_ring

theorem sig_two (a b : V) (j : Nat) :
    (K.add (K.mul (pj K [a, b] j) (K.mul (pj K [a, b] j) (pj K [a, b] j))) (K.neg (pj K [a, b] (j + j + j)))) = K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (LibTlatUpPow.pw K (K.mul a b) j) (pj K [a, b] j)) := by
  rw [LibEsymAdamsGL2.adams3]; lib_ring
end

end LibEsymCauchy3

#print axioms LibEsymCauchy3.c3
#print axioms LibEsymCauchy3.c6
#print axioms LibEsymCauchy3.sym3_tensor
#print axioms LibEsymCauchy3.alt3_tensor
#print axioms LibEsymCauchy3.alt3_zero
#print axioms LibEsymCauchy3.sym3_gl2
#print axioms LibEsymCauchy3.alt3_gl2x2
#print axioms LibEsymCauchy3.sig_two
