/-
  lib/GenTriRS.lean — T46 shared library, cycle 544 (G229, G231, G232): general × upper-triangular RS, Sym² × general, twists.

  Any commutative ring:
    gen_tri_rs     T (n×n) arbitrary, U (m×m) upper triangular: L(T⊗U) = Π_{b<m} L(U_bb·T)        (kron_comm_euler + TriGenRS)
    sym2_gen_rs    A 2×2 upper triangular, U arbitrary: L(Sym²A ⊗ U) = L(a²U) L(adU) L(d²U)        (Sym2Tri + TriGenRS)
    twist_tri_rs   T upper triangular, U arbitrary: L((cT)⊗U)(x) = Π_a L(T_aa·U)(cx)              (TwistLocal + TriGenRS)
  Lean 4 core only, no axioms.
-/
import lib.TriGenRS
import lib.KronDsumR

namespace LibGenTriRS
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibSym2

variable {R : Type} (K : CRing R)

/-- **L(T⊗U) = Π_b L(U_bb·T)** (U upper triangular, T arbitrary). -/
theorem gen_tri_rs (n' m' : Nat) (T U : Nat → Nat → R) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) (x : R) :
    det K ((n' + 1) * (m' + 1)) (imx K (fl (m' + 1) (kron K T U)) x)
      = prodN K (fun b => det K (n' + 1) (imx K (fun i j => K.mul (U b b) (T i j)) x)) (m' + 1) := by
  rw [LibKronDsumR.kron_comm_euler, LibTriGenRS.tri_gen_rs K n' U T x (m' + 1) hU]

/-- **L(Sym²A ⊗ U) = L(a²U) L(adU) L(d²U)** (A upper triangular, U arbitrary). -/
theorem sym2_gen_rs (m' : Nat) (A U : Nat → Nat → R) (h10 : A 1 0 = K.zero) (x : R) :
    det K (3 * (m' + 1)) (imx K (fl (m' + 1) (kron K (s2 K A) U)) x)
      = K.mul (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 0 0) (A 0 0)) (U i j)) x))
          (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 0 0) (A 1 1)) (U i j)) x)))
          (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 1 1) (A 1 1)) (U i j)) x)) := by
  rw [LibTriGenRS.tri_gen_rs K m' (s2 K A) U x 3 (LibSym2Tri.s2_tri K A h10)]
  show K.mul (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 0 0) (A 0 0)) (U i j)) x))
    (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) (U i j)) x))
      (K.mul (det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 1 1) (A 1 1)) (U i j)) x)) K.one)) = _
  rw [h10, show K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) K.zero) = K.mul (A 0 0) (A 1 1) by lib_ring]
  generalize det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 0 0) (A 0 0)) (U i j)) x) = P
  generalize det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 0 0) (A 1 1)) (U i j)) x) = Q
  generalize det K (m' + 1) (imx K (fun i j => K.mul (K.mul (A 1 1) (A 1 1)) (U i j)) x) = S
  lib_ring

/-- **L((cT)⊗U)(x) = Π_a L(T_aa·U)(cx)** (T upper triangular, U arbitrary). -/
theorem twist_tri_rs (n m' : Nat) (T U : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) (c x : R) :
    det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K (fun i j => K.mul c (T i j)) U)) x)
      = prodN K (fun a => det K (m' + 1) (imx K (fun i j => K.mul (T a a) (U i j)) (K.mul c x))) n := by
  rw [LibTwistLocal.twist_kron, LibTriGenRS.tri_gen_rs K m' T U _ n hT]

end LibGenTriRS

#print axioms LibGenTriRS.gen_tri_rs
#print axioms LibGenTriRS.sym2_gen_rs
#print axioms LibGenTriRS.twist_tri_rs
