/-
  lib/TriDet.lean — T46 shared library, cycle 525 (G193, G195): determinants of upper-triangular matrices, traces of tensor powers.

  Any commutative ring, T, U upper triangular:
    det_tri        det T = Π_{i<n} T_ii                                (induction via DetBlock)
    prodN_mul      Π (f i · g i) = Π f · Π g
    det_tri_mul    det(TU) = Π T_ii · Π U_ii                          (TU is upper triangular by TriMul)
    kron_tri_psum  tr(fl(T⊗U))^k = (Σ T_ii^k)(Σ U_jj^k)                (KronPowFlat + TriEuler.tri_psum)
  Lean 4 core only, no axioms.
-/
import lib.NewtonTri

namespace LibTriDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibTriEuler

variable {R : Type} (K : CRing R)

/-- **det T = Π T_ii** (upper triangular). -/
theorem det_tri (T : Nat → Nat → R) : ∀ n, (∀ i j, j < i → i < n → T i j = K.zero) →
    det K n T = prodN K (fun i => T i i) n
  | 0, _ => rfl
  | n + 1, hT => by
    rw [LibDetBlock.det_block K 1 n T (fun i j hi hi' hj => hT i j (Nat.lt_of_lt_of_le hj hi) hi'),
      det_tri T n (fun i j hji hi => hT i j hji (Nat.lt_succ_of_lt hi)), prodN_last, LibDet.det_one]
    rfl

theorem prodN_mul (f g : Nat → R) : ∀ n, prodN K (fun i => K.mul (f i) (g i)) n = K.mul (prodN K f n) (prodN K g n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    rw [prodN_last, prodN_mul f g n, prodN_last K n f, prodN_last K n g]
    generalize prodN K f n = a; generalize prodN K g n = b
    lib_ring

/-- **det(TU) = Π T_ii Π U_ii** (upper triangular). -/
theorem det_tri_mul (n : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < n → U i j = K.zero) :
    det K n (mmul (toSemi K) n T U) = K.mul (prodN K (fun i => T i i) n) (prodN K (fun i => U i i) n) := by
  rw [det_tri K _ n (fun i j hji hi => LibTriMul.tri_mul_lower K n T U hT hU i j hji hi), ← prodN_mul]
  exact LibKronTri.prodN_ext K n _ _ (fun i hi => LibTriMul.tri_mul_diag K n T U hT hU i hi)

/-- **tr(T⊗U)^k = (Σ T_ii^k)(Σ U_jj^k)** (upper triangular). -/
theorem kron_tri_psum (n' m' : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n' + 1 → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) (k : Nat) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K T U)) k)
      = K.mul (sum (toSemi K) (fun i => pw K (T i i) k) (rng (n' + 1))) (sum (toSemi K) (fun j => pw K (U j j) k) (rng (m' + 1))) := by
  rw [LibKronPowFlat.tr_fl_pow, tri_psum K T k (n' + 1) hT, tri_psum K U k (m' + 1) hU]

end LibTriDet

#print axioms LibTriDet.det_tri
#print axioms LibTriDet.det_tri_mul
#print axioms LibTriDet.kron_tri_psum

#print axioms LibTriDet.prodN_mul
