/-
  lib/TriBCRS.lean — T46 shared library, cycle 533 (G204, G207): upper triangular GL3 base change coefficients, x coefficient of Rankin–Selberg.

  Any commutative ring:
    bc3_tri      T 3×3 upper triangular: det(I − xT²) = 1 − (e₁² − 2e₂)x + (e₂² − 2e₁e₃)x² − e₃²x³   (Borel version of agent1 bc3_poly)
    rs_x_coeff   T, U upper triangular: x coefficient cf of L(T⊗U) = −(Σ T_ii)(Σ U_jj)                    (KronTri.fl_tri + cf_one + TriDet)
  Lean 4 core only, no axioms.
-/
import lib.BaseChangeTri

namespace LibTriBCRS
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibTriCoeff

variable {R : Type} (K : CRing R)

/-- **GL3 upper triangular base change: Π(1 − t_i²x) in terms of e_k.** -/
theorem bc3_tri (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < 3 → T i j = K.zero) (x : R) :
    det K 3 (imx K (mpow (toSemi K) 3 T 2) x) = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (LibNewtonTri4.esym4 K (fun i => T i i) 3).1 (LibNewtonTri4.esym4 K (fun i => T i i) 3).1) (K.neg (K.mul (K.add K.one K.one) (LibNewtonTri4.esym4 K (fun i => T i i) 3).2.1))) x))) (K.mul (K.add (K.mul (LibNewtonTri4.esym4 K (fun i => T i i) 3).2.1 (LibNewtonTri4.esym4 K (fun i => T i i) 3).2.1) (K.neg (K.mul (K.add K.one K.one) (K.mul (LibNewtonTri4.esym4 K (fun i => T i i) 3).1 (LibNewtonTri4.esym4 K (fun i => T i i) 3).2.2.1)))) (K.mul x x))) (K.neg (K.mul (K.mul (LibNewtonTri4.esym4 K (fun i => T i i) 3).2.2.1 (LibNewtonTri4.esym4 K (fun i => T i i) 3).2.2.1) (K.mul (K.mul x x) x))) := by
  rw [LibBaseChangeTri.bc_tri K 3 T hT 2 x]
  show K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (T 0 0)) (T 0 0)) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (T 1 1)) (T 1 1)) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (T 2 2)) (T 2 2)) x))) K.one)) = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.add (K.add (K.add K.zero (T 0 0)) (T 1 1)) (T 2 2)) (K.add (K.add (K.add K.zero (T 0 0)) (T 1 1)) (T 2 2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))) (K.mul (T 2 2) (K.add (K.add K.zero (T 0 0)) (T 1 1))))))) x))) (K.mul (K.add (K.mul (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))) (K.mul (T 2 2) (K.add (K.add K.zero (T 0 0)) (T 1 1)))) (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))) (K.mul (T 2 2) (K.add (K.add K.zero (T 0 0)) (T 1 1))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.add (K.add K.zero (T 0 0)) (T 1 1)) (T 2 2)) (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (K.mul (T 0 0) K.zero)))) (K.mul (T 2 2) (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))))))))) (K.mul x x))) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (K.mul (T 0 0) K.zero)))) (K.mul (T 2 2) (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))))) (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (K.mul (T 0 0) K.zero)))) (K.mul (T 2 2) (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0))))))) (K.mul (K.mul x x) x)))
  lib_ring

/-- **x coefficient of L(T⊗U) = −tr T tr U** (upper triangular). -/
theorem rs_x_coeff (n' m' : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n' + 1 → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) :
    cf K (fun p => fl (m' + 1) (kron K T U) p p) ((n' + 1) * (m' + 1)) 1
      = K.neg (K.mul (sum (toSemi K) (fun i => pw K (T i i) 1) (rng (n' + 1))) (sum (toSemi K) (fun j => pw K (U j j) 1) (rng (m' + 1)))) := by
  rw [LibBaseChangeTri.cf_one, ← LibNewtonTri.ps_sum,
    ← LibTriEuler.tri_psum K (fl (m' + 1) (kron K T U)) 1 _ (LibKronTri.fl_tri K (n' + 1) m' T U hT hU),
    Nat.mul_comm (n' + 1) (m' + 1), LibTriDet.kron_tri_psum K n' m' T U hT hU 1]

end LibTriBCRS

#print axioms LibTriBCRS.bc3_tri
#print axioms LibTriBCRS.rs_x_coeff
