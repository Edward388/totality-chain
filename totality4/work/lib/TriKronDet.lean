/-
  lib/TriKronDet.lean — T46 shared library, cycle 535 (G210, G211): determinant of upper triangular tensors, upper triangular Sym² coefficients.

  Any commutative ring:
    prodN_const      Π_{i<m} c = c^m
    prodN_pw         Π_a (f a)^m = (Π_a f a)^m
    kron_tri_det     T (n×n), U (m×m) upper triangular: det(fl(T⊗U)) = (det T)^m (det U)^n
    sym2_tri_c1      A₁₀ = 0: x coefficient of L(Sym²A) = −(a² + ad + d²)
    sym2_tri_c3      A₁₀ = 0: x³ coefficient of L(Sym²A) = (−a²)(−ad)(−d²)
  Lean 4 core only, no axioms.
-/
import lib.TriUnip

namespace LibTriKronDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibDivModOwn
  LibTriEuler LibTriCoeff LibSym2

variable {R : Type} (K : CRing R)

theorem prodN_const (c : R) : ∀ m, prodN K (fun _ => c) m = pw K c m
  | 0 => rfl
  | m + 1 => by rw [prodN_last, prodN_const c m]; rfl

theorem prodN_pw (f : Nat → R) (m : Nat) : ∀ n, prodN K (fun a => pw K (f a) m) n = pw K (prodN K f n) m
  | 0 => by
    show K.one = pw K K.one m
    exact (LibTriUnip.prodN_one K m).symm.trans (prodN_const K K.one m)
  | n + 1 => by
    rw [prodN_last, prodN_pw f m n, prodN_last K n f, LibCentralBinom2.pw_mul]

/-- **det(T⊗U) = (det T)^m (det U)^n** (upper triangular). -/
theorem kron_tri_det (n m' : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) :
    det K (n * (m' + 1)) (fl (m' + 1) (kron K T U))
      = K.mul (pw K (det K n T) (m' + 1)) (pw K (det K (m' + 1) U) n) := by
  rw [LibTriDet.det_tri K _ _ (LibKronTri.fl_tri K n m' T U hT hU), LibKronTri.prodN_flat,
    LibTriDet.det_tri K T n hT, LibTriDet.det_tri K U (m' + 1) hU]
  have e : prodN K (fun a => prodN K (fun b => fl (m' + 1) (kron K T U) (a * (m' + 1) + b) (a * (m' + 1) + b)) (m' + 1)) n
      = prodN K (fun a => K.mul (pw K (T a a) (m' + 1)) (prodN K (fun b => U b b) (m' + 1))) n :=
    LibKronTri.prodN_ext K n _ _ (fun a _ => by
      refine Eq.trans (LibKronTri.prodN_ext K (m' + 1) _ (fun b => K.mul (T a a) (U b b)) (fun b hb => by
        show K.mul (T (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).1)
          (U (dm (m' + 1) (a * (m' + 1) + b)).2 (dm (m' + 1) (a * (m' + 1) + b)).2) = _
        rw [dm_spec m' a b hb])) ?_
      rw [LibTriDet.prodN_mul, prodN_const])
  rw [e, LibTriDet.prodN_mul, prodN_pw, prodN_const]

variable (A : Nat → Nat → R) (h10 : A 1 0 = K.zero)

include h10 in
/-- **x coefficient of L(Sym²A) = −(a² + ad + d²).** -/
theorem sym2_tri_c1 :
    cf K (fun i => s2 K A i i) 3 1 = K.neg (K.add (K.add (K.mul (A 0 0) (A 0 0)) (K.mul (A 0 0) (A 1 1))) (K.mul (A 1 1) (A 1 1))) := by
  rw [LibBaseChangeTri.cf_one]
  show K.neg (K.add (K.add (K.add K.zero (K.mul K.one (K.mul (A 0 0) (A 0 0))))
      (K.mul K.one (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.mul K.one (K.mul (A 1 1) (A 1 1)))) = _
  rw [h10]; lib_ring

include h10 in
/-- **x³ coefficient of L(Sym²A) = (−a²)(−ad)(−d²).** -/
theorem sym2_tri_c3 :
    cf K (fun i => s2 K A i i) 3 3
      = K.mul (K.mul (K.neg (K.mul (A 0 0) (A 0 0))) (K.neg (K.mul (A 0 0) (A 1 1)))) (K.neg (K.mul (A 1 1) (A 1 1))) := by
  rw [LibBaseChangeTri.cf_diag]
  show K.mul (K.neg (K.mul (A 0 0) (A 0 0))) (K.mul (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))
      (K.mul (K.neg (K.mul (A 1 1) (A 1 1))) K.one)) = _
  rw [h10]; lib_ring

end LibTriKronDet

#print axioms LibTriKronDet.kron_tri_det
#print axioms LibTriKronDet.sym2_tri_c1
#print axioms LibTriKronDet.sym2_tri_c3

#print axioms LibTriKronDet.prodN_const
#print axioms LibTriKronDet.prodN_pw
