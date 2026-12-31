/-
  lib/TriSymRS.lean — T46 shared library, cycle 546 (G234, G235, G237): Sym³ × general, trace of upper triangular × general, Sym² × Sym².

  any commutative ring:
    sym3_gen_rs    A 2×2 upper triangular, U arbitrary: L(Sym³A ⊗ U) = L(a³U) L(a²dU) L(ad²U) L(d³U)
    tri_gen_psum   T upper triangular, U arbitrary: tr(fl(T⊗U))^k = (Σ T_aa^k) · tr U^k
    sym2_sym2_tri  A, B 2×2 upper triangular: L(Sym²A ⊗ Sym²B) = Π_aΠ_b (1 − (Sym²A)_aa (Sym²B)_bb x)
  Lean 4 core only, no axioms.
-/
import lib.BlockRS

namespace LibTriSymRS
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym3

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (h10 : A 1 0 = K.zero)

include h10 in
theorem s3d0 : s3 K A 0 0 = (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) := by
  show (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0))) (K.mul K.one K.one))) = _
  first | (rw [h10]; lib_ring) | lib_ring

include h10 in
theorem s3d1 : s3 K A 1 1 = (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) := by
  show (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (A 0 0) (A 0 0))) (K.mul (A 1 1) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) (A 0 0)) (K.mul K.one (A 0 1))))) = _
  first | (rw [h10]; lib_ring) | lib_ring

include h10 in
theorem s3d2 : s3 K A 2 2 = (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) := by
  show (K.add (K.mul K.one (K.mul (K.mul K.one (A 0 0)) (K.mul (K.mul (A 1 1) (A 1 1)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) K.one) (K.mul (A 1 1) (A 0 1))))) = _
  first | (rw [h10]; lib_ring) | lib_ring

include h10 in
theorem s3d3 : s3 K A 3 3 = (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) := by
  show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) K.one))) = _
  first | (rw [h10]; lib_ring) | lib_ring

include h10 in
/-- **L(Sym³A ⊗ U) = Π_j L(a^(3−j) d^j U)** (A upper triangular, U arbitrary). -/
theorem sym3_gen_rs (m' : Nat) (U : Nat → Nat → R) (x : R) :
    det K (4 * (m' + 1)) (imx K (fl (m' + 1) (kron K (s3 K A) U)) x) = K.mul (K.mul (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (U i j)) x)) (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) (U i j)) x))) (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) (U i j)) x))) (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) (U i j)) x)) := by
  rw [LibTriGenRS.tri_gen_rs K m' (s3 K A) U x 4 (LibSym3Tri.s3_tri K A h10)]
  show K.mul (det K (m' + 1) (imx K (fun i j => K.mul (s3 K A 0 0) (U i j)) x)) (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (s3 K A 1 1) (U i j)) x)) (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (s3 K A 2 2) (U i j)) x)) (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (s3 K A 3 3) (U i j)) x)) K.one))) = _
  rw [s3d0 K A h10, s3d1 K A h10, s3d2 K A h10, s3d3 K A h10]
  generalize (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (U i j)) x)) = P0
  generalize (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) (U i j)) x)) = P1
  generalize (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) (U i j)) x)) = P2
  generalize (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) (U i j)) x)) = P3
  lib_ring

/-- **tr(T⊗U)^k = (Σ T_aa^k) tr U^k** (T upper triangular, U arbitrary). -/
theorem tri_gen_psum (n' m' : Nat) (T U : Nat → Nat → R) (hT : ∀ i j, j < i → i < n' + 1 → T i j = K.zero) (k : Nat) :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K T U)) k)
      = K.mul (sum (toSemi K) (fun i => pw K (T i i) k) (rng (n' + 1))) (trace (toSemi K) (m' + 1) (mpow (toSemi K) (m' + 1) U k)) := by
  rw [LibKronPowFlat.tr_fl_pow, LibTriEuler.tri_psum K T k (n' + 1) hT]

include h10 in
/-- **L(Sym²A ⊗ Sym²B) = Π_aΠ_b(1 − s_aa(A) s_bb(B) x)** (A, B upper triangular). -/
theorem sym2_sym2_tri (B : Nat → Nat → R) (h10' : B 1 0 = K.zero) (x : R) :
    det K (3 * 3) (imx K (fl 3 (kron K (s2 K A) (s2 K B))) x)
      = prodN K (fun a => prodN K (fun b => K.add K.one (K.neg (K.mul (K.mul (s2 K A a a) (s2 K B b b)) x))) 3) 3 :=
  LibKronTri.kron_tri_euler K 3 2 (s2 K A) (s2 K B) x (LibSym2Tri.s2_tri K A h10) (LibSym2Tri.s2_tri K B h10')

end LibTriSymRS

#print axioms LibTriSymRS.sym3_gen_rs
#print axioms LibTriSymRS.tri_gen_psum
#print axioms LibTriSymRS.sym2_sym2_tri

#print axioms LibTriSymRS.s3d0
#print axioms LibTriSymRS.s3d1
#print axioms LibTriSymRS.s3d2
#print axioms LibTriSymRS.s3d3
