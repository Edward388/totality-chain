/-
  lib/EsymProdDet.lean — T46 shared library: determinant and length of a tensor product of root lists.
    one_pw      1^k = 1
    ln_prod     ln (A ⊗ B) = ln A · ln B
    prd_prod    det (A ⊗ B) = (det A)^(ln B) · (det B)^(ln A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymDet

namespace LibEsymProdDet
open DetChain LibRing LibEsymProdL LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem one_pw : ∀ k : Nat, LibTlatUpPow.pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (LibTlatUpPow.pw K K.one k) K.one = K.one; rw [one_pw k]; lib_ring

theorem ln_prod (B : List V) : ∀ A : List V, ln (prodList K A B) = ln A * ln B
  | [] => by show 0 = 0 * ln B; lib_nat
  | x :: A => by
    show ln (B.map (K.mul x) ++ prodList K A B) = (ln A + 1) * ln B
    rw [ln_app, ln_map, ln_prod B A]; lib_nat

/-- **det (A ⊗ B) = (det A)^(ln B) (det B)^(ln A).** -/
theorem prd_prod (B : List V) : ∀ A : List V,
    prd K (prodList K A B) = K.mul (LibTlatUpPow.pw K (prd K A) (ln B)) (LibTlatUpPow.pw K (prd K B) (ln A))
  | [] => by show K.one = K.mul (LibTlatUpPow.pw K K.one (ln B)) K.one; rw [one_pw K]; lib_ring
  | x :: A => by
    show prd K (B.map (K.mul x) ++ prodList K A B)
      = K.mul (LibTlatUpPow.pw K (K.mul x (prd K A)) (ln B)) (LibTlatUpPow.pw K (prd K B) (ln A + 1))
    rw [prd_app, prd_map, prd_prod B A, pw_mul,
      show LibTlatUpPow.pw K (prd K B) (ln A + 1) = K.mul (LibTlatUpPow.pw K (prd K B) (ln A)) (prd K B) from rfl]
    lib_ring
end

end LibEsymProdDet

#print axioms LibEsymProdDet.one_pw
#print axioms LibEsymProdDet.ln_prod
#print axioms LibEsymProdDet.prd_prod
