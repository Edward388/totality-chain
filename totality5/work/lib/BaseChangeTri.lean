/-
  lib/BaseChangeTri.lean — T46 shared library, cycle 532 (G203, G205, G206): base change and local-factor coefficients of an upper-triangular Satake matrix.

  Any commutative ring, T upper triangular (n×n), t_i = T_ii:
    bc_tri       det(I − x T^k) = Π_{i<n}(1 − t_i^k x)       (base change of degree k: Frob ↦ Frob^k; TriPow + TriEuler)
    cf_one       cf n 1 = −Σ_{i<n} t_i                          (x coefficient = −trace)
    cf_diag      cf n n = Π_{i<n}(−t_i)                         (top coefficient = (−1)^n det)
  (Borel-form version of agent1 BaseChangeLocal: no diagonalizability hypothesis.)
  Lean 4 core only, no axioms.
-/
import lib.TriCoeff

namespace LibBaseChangeTri
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibTriEuler LibTriCoeff

variable {R : Type} (K : CRing R)

/-- **det(I − xT^k) = Π(1 − t_i^k x).** -/
theorem bc_tri (n : Nat) (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) (k : Nat) (x : R) :
    det K n (imx K (mpow (toSemi K) n T k) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (pw K (T i i) k) x))) n := by
  have ⟨h1, h2⟩ := LibTriPow.tri_pow K n T hT k
  rw [tri_euler K _ x n h1]
  exact LibKronTri.prodN_ext K n _ _ (fun i hi => by rw [h2 i hi])

variable (t : Nat → R)

/-- **cf n 1 = −Σ t_i.** -/
theorem cf_one : ∀ n, cf K t n 1 = K.neg (LibNewtonTri.ps K t 1 n)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | n + 1 => by
    show K.add (cf K t n 1) (K.neg (K.mul (t n) (cf K t n 0))) = K.neg (K.add (LibNewtonTri.ps K t 1 n) (K.mul K.one (t n)))
    rw [cf_one n, cf_zero]
    generalize LibNewtonTri.ps K t 1 n = P
    lib_ring

/-- **cf n n = Π(−t_i).** -/
theorem cf_diag : ∀ n, cf K t n n = prodN K (fun i => K.neg (t i)) n
  | 0 => rfl
  | n + 1 => by
    show K.add (cf K t n (n + 1)) (K.neg (K.mul (t n) (cf K t n n))) = _
    rw [cf_top K t n (n + 1) (Nat.lt_succ_self n), cf_diag n, prodN_last]
    generalize prodN K (fun i => K.neg (t i)) n = P
    show K.add K.zero (K.neg (K.mul (t n) P)) = K.mul P (K.neg (t n))
    lib_ring

end LibBaseChangeTri

#print axioms LibBaseChangeTri.bc_tri
#print axioms LibBaseChangeTri.cf_one
#print axioms LibBaseChangeTri.cf_diag
