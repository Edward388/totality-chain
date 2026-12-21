/-
  lib/DirLocal.lean — T46 shared library, cycle 773 (G692): Dirichlet convolution and products of local factors (at prime powers).

    dconv_local_dsum   f(p^j) = a(A)_j, g(p^j) = a(B)_j (j ≤ N) ⇒ (f ⋆ g)(p^k) = a(A ⊕ B)_k   (k ≤ N)
    dconv_local_mul    same hypotheses ⇒ (f ⋆ g)(p^k) = [X^k] (det(I − X·ιA) det(I − X·ιB))⁻¹
  (a(M)_k = [X^k] det(I − X·ιM)⁻¹, any square matrix, any commutative ring.)
  Lean 4 core only, no axioms.
-/
import lib.DirConvPow

namespace LibDirLocal
open DetChain LibRing LibNewton LibTPoly LibTPChar LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

/-- **(f ⋆ g)(p^k) = a(A ⊕ B)_k.** -/
theorem dconv_local_dsum {p : Nat} (hp : LibPrimePow.Prime p) (N n m k : Nat) (hk : k ≤ N) (A B : Nat → Nat → R) (f g : Nat → R)
    (hf : ∀ j, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N n A)) j)
    (hg : ∀ j, j ≤ N → g (p ^ j) = coeff K N (tinv K N (Dm K N m B)) j) :
    LibDirConv.dconv K f g (p ^ k) = coeff K N (tinv K N (Dm K N (n + m) (LibEulerSum.dsum K A B n))) k := by
  rw [LibDirConvPow.dconv_pow K hp, coeff_inv_dsum K N n m k hk]
  exact LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => hf i (Nat.le_trans hi hk)) (fun j hj => hg j (Nat.le_trans hj hk))

/-- **(f ⋆ g)(p^k) = [X^k] (D_A D_B)⁻¹.** -/
theorem dconv_local_mul {p : Nat} (hp : LibPrimePow.Prime p) (N n m k : Nat) (hk : k ≤ N) (A B : Nat → Nat → R) (f g : Nat → R)
    (hf : ∀ j, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N n A)) j)
    (hg : ∀ j, j ≤ N → g (p ^ j) = coeff K N (tinv K N (Dm K N m B)) j) :
    LibDirConv.dconv K f g (p ^ k) = coeff K N (tinv K N ((tpR K N).mul (Dm K N n A) (Dm K N m B))) k := by
  have e : tinv K N ((tpR K N).mul (Dm K N n A) (Dm K N m B)) = (tpR K N).mul (tinv K N (Dm K N n A)) (tinv K N (Dm K N m B)) := by
    have h0 : coeff K N ((tpR K N).mul (Dm K N n A) (Dm K N m B)) 0 = K.one := by
      rw [coeff_mul K N _ _ 0 (Nat.zero_le N)]
      show K.mul (coeff K N (Dm K N n A) 0) (coeff K N (Dm K N m B) 0) = K.one
      rw [D0, D0]; lib_ring
    exact inv_unique (tpR K N) _ _ _ (mul_tinv K N _ h0)
      (inv_mul (tpR K N) _ _ _ _ (mul_tinv K N _ (D0 K N n A)) (mul_tinv K N _ (D0 K N m B)))
  rw [e, coeff_mul K N _ _ k hk, LibDirConvPow.dconv_pow K hp]
  exact LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => hf i (Nat.le_trans hi hk)) (fun j hj => hg j (Nat.le_trans hj hk))

end LibDirLocal

#print axioms LibDirLocal.dconv_local_dsum
#print axioms LibDirLocal.dconv_local_mul
