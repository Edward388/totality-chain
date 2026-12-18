/-
  lib/EsymCauchy2.lean — T46 shared library: Cauchy decomposition of the squares of a tensor product on power-sum
  characters, and the third powers of A ⊗ [x, y].
    pj_sym2_tensor  p_j(Sym^2(A ⊗ B)) = p_j(Sym^2 A) p_j(Sym^2 B) + p_j(Lambda^2 A) p_j(Lambda^2 B)
    pj_alt2_tensor  p_j(Lambda^2(A ⊗ B)) = p_j(Sym^2 A) p_j(Lambda^2 B) + p_j(Lambda^2 A) p_j(Sym^2 B)
    pj_sym2_std, pj_alt2_std   p_j(Sym^2 [x, y]) = x^2j + (xy)^j + y^2j,  p_j(Lambda^2 [x, y]) = (xy)^j
    sym3_std2, alt3_std2       36 p_j(Sym^3 / Lambda^3 (A ⊗ [x, y])) = 6p_j(Sym^3 / Lambda^3 A) 6p_j(Sym^3 [x, y]) + 12 sig A (xy)^j p_j[x, y]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCauchy3
import lib.EsymSq2Tensor
import lib.EsymCGAdams

namespace LibEsymCauchy2
open DetChain LibRing LibNewton LibEsymSymPow LibEsymAltK LibEsymAltKChar LibEsymCubeChar LibEsymProdL LibEsymSymDet
  LibEsymAdams LibEsymSym2Alt2 LibEsymCauchy3

section
variable {V : Type} (K : CRing V)

theorem pj_sym2L (L : List V) (j : Nat) : pj K (symk K L 2) j = pj K (sym2L K L) j :=
  LibEsymCGAdams.pj_perm K (symk_two K L) j

theorem pj_alt2L (L : List V) (j : Nat) : pj K (altk K L 2) j = pj K (alt2L K L) j :=
  LibEsymCGAdams.pj_perm K (altk_two K L) j

/-- **Cauchy decomposition of Sym^2 of a tensor product.** -/
theorem pj_sym2_tensor (A B : List V) (j : Nat) :
    pj K (symk K (prodList K A B) 2) j
      = K.add (K.mul (pj K (symk K A 2) j) (pj K (symk K B 2) j)) (K.mul (pj K (altk K A 2) j) (pj K (altk K B 2) j)) := by
  rw [pj_sym2L, LibEsymCGAdams.pj_perm K (LibEsymSq2Tensor.sym2_tensor K B A) j, pj_app, pj_prod, pj_prod,
    pj_sym2L, pj_sym2L, pj_alt2L, pj_alt2L]

/-- **Cauchy decomposition of Lambda^2 of a tensor product.** -/
theorem pj_alt2_tensor (A B : List V) (j : Nat) :
    pj K (altk K (prodList K A B) 2) j
      = K.add (K.mul (pj K (symk K A 2) j) (pj K (altk K B 2) j)) (K.mul (pj K (altk K A 2) j) (pj K (symk K B 2) j)) := by
  rw [pj_alt2L, LibEsymCGAdams.pj_perm K (LibEsymSq2Tensor.alt2_tensor K B A) j, pj_app, pj_prod, pj_prod,
    pj_sym2L, pj_sym2L, pj_alt2L, pj_alt2L]

theorem pj_alt2_std (x y : V) (j : Nat) : pj K (altk K [x, y] 2) j = (LibTlatUpPow.pw K (K.mul x y) j) := by
  rw [pj_alt2L]
  show K.add (LibTlatUpPow.pw K (K.mul x y) j) K.zero = _
  lib_ring

theorem pj_sym2_std (x y : V) (j : Nat) :
    pj K (symk K [x, y] 2) j = K.add (K.add (LibTlatUpPow.pw K (K.mul x x) j) (LibTlatUpPow.pw K (K.mul x y) j)) (LibTlatUpPow.pw K (K.mul y y) j) := by
  rw [pj_sym2L]
  show K.add (LibTlatUpPow.pw K (K.mul x x) j) (K.add (LibTlatUpPow.pw K (K.mul x y) j) (K.add (LibTlatUpPow.pw K (K.mul y y) j) K.zero)) = _
  lib_ring

theorem sym3_std2 (A : List V) (x y : V) (j : Nat) :
    K.mul (castN K 6) (K.mul (castN K 6) (pj K (symk K (prodList K A [x, y]) 3) j))
      = K.add (K.mul (K.mul (castN K 6) (pj K (symk K A 3) j)) (K.mul (castN K 6) (pj K (symk K [x, y] 3) j)))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))) (K.mul (K.add (K.mul (pj K A j) (K.mul (pj K A j) (pj K A j))) (K.neg (pj K A (j + j + j)))) (K.mul (LibTlatUpPow.pw K (K.mul x y) j) (pj K [x, y] j)))) := by
  rw [sym3_tensor, alt3_zero K [x, y] rfl, sig_two]; lib_ring

theorem alt3_std2 (A : List V) (x y : V) (j : Nat) :
    K.mul (castN K 6) (K.mul (castN K 6) (pj K (altk K (prodList K A [x, y]) 3) j))
      = K.add (K.mul (K.mul (castN K 6) (pj K (altk K A 3) j)) (K.mul (castN K 6) (pj K (symk K [x, y] 3) j)))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))))))))) (K.mul (K.add (K.mul (pj K A j) (K.mul (pj K A j) (pj K A j))) (K.neg (pj K A (j + j + j)))) (K.mul (LibTlatUpPow.pw K (K.mul x y) j) (pj K [x, y] j)))) := by
  rw [alt3_tensor, alt3_zero K [x, y] rfl, sig_two]; lib_ring
end

end LibEsymCauchy2

#print axioms LibEsymCauchy2.pj_sym2L
#print axioms LibEsymCauchy2.pj_alt2L
#print axioms LibEsymCauchy2.pj_sym2_tensor
#print axioms LibEsymCauchy2.pj_alt2_tensor
#print axioms LibEsymCauchy2.pj_alt2_std
#print axioms LibEsymCauchy2.pj_sym2_std
#print axioms LibEsymCauchy2.sym3_std2
#print axioms LibEsymCauchy2.alt3_std2
