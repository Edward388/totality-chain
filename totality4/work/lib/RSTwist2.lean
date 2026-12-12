/-
  lib/RSTwist2.lean — T46 shared library, cycle 573 (G279, G280): RS with a GL2 Borel form is a product of two twists.

  Any commutative ring, X arbitrary (n×n), B 2×2, B₁₀ = 0 (a = B₀₀, d = B₁₁):
    rs_tri2        L(X⊗B)(x) = L(X)(a x) · L(X)(d x)
    rs_sym2_tri2   L(Sym²A⊗B)(x) = L(Sym²A)(ax) · L(Sym²A)(dx)          (any A)
    rs_sym3_tri2   L(Sym³A⊗B)(x) = L(Sym³A)(ax) · L(Sym³A)(dx)          (Borel version of agent1 Sym³ × GL2 RS)
  (GenTriRS.gen_tri_rs + TwistLocal.twist_euler.)
  Lean 4 core only, no axioms.
-/
import lib.SU2Cassini

namespace LibRSTwist2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen

variable {R : Type} (K : CRing R)

/-- **L(X⊗B)(x) = L(X)(ax) L(X)(dx)** (B 2×2 upper triangular). -/
theorem rs_tri2 (n' : Nat) (X B : Nat → Nat → R) (h10 : B 1 0 = K.zero) (x : R) :
    det K ((n' + 1) * (1 + 1)) (imx K (fl (1 + 1) (kron K X B)) x)
      = K.mul (det K (n' + 1) (imx K X (K.mul (B 0 0) x))) (det K (n' + 1) (imx K X (K.mul (B 1 1) x))) := by
  rw [LibGenTriRS.gen_tri_rs K n' 1 X B (LibTriUnip.tri2 K B h10) x]
  show K.mul (det K (n' + 1) (imx K (fun i j => K.mul (B 0 0) (X i j)) x))
    (K.mul (det K (n' + 1) (imx K (fun i j => K.mul (B 1 1) (X i j)) x)) K.one) = _
  rw [LibTwistLocal.twist_euler, LibTwistLocal.twist_euler]
  generalize det K (n' + 1) (imx K X (K.mul (B 0 0) x)) = U
  generalize det K (n' + 1) (imx K X (K.mul (B 1 1) x)) = W
  lib_ring

theorem rs_sym2_tri2 (A B : Nat → Nat → R) (h10 : B 1 0 = K.zero) (x : R) :
    det K ((2 + 1) * (1 + 1)) (imx K (fl (1 + 1) (kron K (LibSym2.s2 K A) B)) x)
      = K.mul (det K 3 (imx K (LibSym2.s2 K A) (K.mul (B 0 0) x))) (det K 3 (imx K (LibSym2.s2 K A) (K.mul (B 1 1) x))) :=
  rs_tri2 K 2 (LibSym2.s2 K A) B h10 x

theorem rs_sym3_tri2 (A B : Nat → Nat → R) (h10 : B 1 0 = K.zero) (x : R) :
    det K ((3 + 1) * (1 + 1)) (imx K (fl (1 + 1) (kron K (LibSym3.s3 K A) B)) x)
      = K.mul (det K 4 (imx K (LibSym3.s3 K A) (K.mul (B 0 0) x))) (det K 4 (imx K (LibSym3.s3 K A) (K.mul (B 1 1) x))) :=
  rs_tri2 K 3 (LibSym3.s3 K A) B h10 x

end LibRSTwist2

#print axioms LibRSTwist2.rs_tri2
#print axioms LibRSTwist2.rs_sym2_tri2
#print axioms LibRSTwist2.rs_sym3_tri2
