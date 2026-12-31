/-
  lib/EllSym3RS.lean — T46 shared library, cycle 830 (G811, G812): Sym³ of an elliptic curve and RS of two elliptic curves — local coefficients and GL4 recursion.

    ell_s3_c1 … c4     A = comp(a, d): c_k(Sym³A) = (a³ − 2ad, da⁴ − 3a²d² + 2d³, d³(a³ − 2ad), d⁶)
    ell_rs_c1 … c4     comp(a₁, d₁) ⊗ comp(a₂, d₂): (a₁a₂, d₂a₁² + d₁a₂² − 2d₁d₂, d₁d₂a₁a₂, d₁²d₂²)
    ell_s3_rec, ell_rs_rec   GL4 recursion
  Lean 4 core only, no axioms.
-/
import lib.CompDir

namespace LibEllSym3RS
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet LibEllL

variable {R : Type} (K : CRing R) (a d a1 d1 a2 d2 : R)

theorem ell_s3_c1 : LibCharPolyC.c K 1 4 (LibSym3.s3 K (comp K a d)) = (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.mul (K.add K.one K.one) a) d))) := by
  rw [LibSym3CoefTP.s3_c1]
  show (K.add (K.mul (K.mul (K.add a K.zero) (K.add a K.zero)) (K.add a K.zero)) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add a K.zero)) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))))) = (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.mul (K.add K.one K.one) a) d)))
  lib_ring

theorem ell_s3_c2 : LibCharPolyC.c K 2 4 (LibSym3.s3 K (comp K a d)) = (K.add (K.add (K.mul (K.mul (K.mul (K.mul d a) a) a) a) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) a) a) d) d))) (K.mul (K.mul (K.mul (K.add K.one K.one) d) d) d)) := by
  rw [LibSym3CoefTP.s3_c2]
  show (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))) (K.add a K.zero)) (K.add a K.zero)) (K.add a K.zero)) (K.add a K.zero)) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add a K.zero)) (K.add a K.zero)) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))))) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))))) = (K.add (K.add (K.mul (K.mul (K.mul (K.mul d a) a) a) a) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) a) a) d) d))) (K.mul (K.mul (K.mul (K.add K.one K.one) d) d) d))
  lib_ring

theorem ell_s3_c3 : LibCharPolyC.c K 3 4 (LibSym3.s3 K (comp K a d)) = (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.mul (K.add K.one K.one) a) d)))) := by
  rw [LibSym3CoefTP.s3_c3]
  show (K.mul (K.mul (K.mul (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul (K.mul (K.add a K.zero) (K.add a K.zero)) (K.add a K.zero)) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add a K.zero)) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))))))) = (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.mul (K.add K.one K.one) a) d))))
  lib_ring

theorem ell_s3_c4 : LibCharPolyC.c K 4 4 (LibSym3.s3 K (comp K a d)) = (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d) d) d) := by
  rw [LibSym3CoefTP.s3_c4]
  show (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) = (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d) d) d)
  lib_ring

theorem ell_rs_c1 : LibCharPolyC.c K 1 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)) = (K.mul a1 a2) := by
  rw [LibTensorCoefTP.k4_c1]
  show (K.mul (K.add a1 K.zero) (K.add a2 K.zero)) = (K.mul a1 a2)
  lib_ring

theorem ell_rs_c2 : LibCharPolyC.c K 2 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)) = (K.add (K.add (K.mul (K.mul d2 a1) a1) (K.mul (K.mul d1 a2) a2)) (K.neg (K.mul (K.mul (K.add K.one K.one) d1) d2))) := by
  rw [LibTensorCoefTP.k4_c2]
  show (K.add (K.add (K.mul (K.mul (K.add (K.mul a2 K.zero) (K.neg (K.mul (K.neg d2) K.one))) (K.add a1 K.zero)) (K.add a1 K.zero)) (K.mul (K.mul (K.add (K.mul a1 K.zero) (K.neg (K.mul (K.neg d1) K.one))) (K.add a2 K.zero)) (K.add a2 K.zero))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul a1 K.zero) (K.neg (K.mul (K.neg d1) K.one)))) (K.add (K.mul a2 K.zero) (K.neg (K.mul (K.neg d2) K.one)))))) = (K.add (K.add (K.mul (K.mul d2 a1) a1) (K.mul (K.mul d1 a2) a2)) (K.neg (K.mul (K.mul (K.add K.one K.one) d1) d2)))
  lib_ring

theorem ell_rs_c3 : LibCharPolyC.c K 3 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)) = (K.mul (K.mul (K.mul d1 d2) a1) a2) := by
  rw [LibTensorCoefTP.k4_c3]
  show (K.mul (K.mul (K.mul (K.add (K.mul a1 K.zero) (K.neg (K.mul (K.neg d1) K.one))) (K.add (K.mul a2 K.zero) (K.neg (K.mul (K.neg d2) K.one)))) (K.add a1 K.zero)) (K.add a2 K.zero)) = (K.mul (K.mul (K.mul d1 d2) a1) a2)
  lib_ring

theorem ell_rs_c4 : LibCharPolyC.c K 4 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)) = (K.mul (K.mul (K.mul d1 d1) d2) d2) := by
  rw [LibTensorCoefTP.k4_c4]
  show (K.mul (K.mul (K.mul (K.add (K.mul a1 K.zero) (K.neg (K.mul (K.neg d1) K.one))) (K.add (K.mul a1 K.zero) (K.neg (K.mul (K.neg d1) K.one)))) (K.add (K.mul a2 K.zero) (K.neg (K.mul (K.neg d2) K.one)))) (K.add (K.mul a2 K.zero) (K.neg (K.mul (K.neg d2) K.one)))) = (K.mul (K.mul (K.mul d1 d1) d2) d2)
  lib_ring

theorem ell_s3_rec (N k : Nat) (h : k + 4 ≤ N) :
    coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K (comp K a d)))) (k + 4)
      = K.add (K.add (K.add (K.mul (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.mul (K.add K.one K.one) a) d))) (coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K (comp K a d)))) (k + 3)))
          (K.neg (K.mul (K.add (K.add (K.mul (K.mul (K.mul (K.mul d a) a) a) a) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) a) a) d) d))) (K.mul (K.mul (K.mul (K.add K.one K.one) d) d) d)) (coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K (comp K a d)))) (k + 2)))))
          (K.mul (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.mul (K.add K.one K.one) a) d)))) (coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K (comp K a d)))) (k + 1))))
          (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d) d) d) (coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K (comp K a d)))) k))) := by
  rw [LibHeckeGL34.gl4_rec K N k h, ell_s3_c1, ell_s3_c2, ell_s3_c3, ell_s3_c4]

theorem ell_rs_rec (N k : Nat) (h : k + 4 ≤ N) :
    coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)))) (k + 4)
      = K.add (K.add (K.add (K.mul (K.mul a1 a2) (coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)))) (k + 3)))
          (K.neg (K.mul (K.add (K.add (K.mul (K.mul d2 a1) a1) (K.mul (K.mul d1 a2) a2)) (K.neg (K.mul (K.mul (K.add K.one K.one) d1) d2))) (coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)))) (k + 2)))))
          (K.mul (K.mul (K.mul (K.mul d1 d2) a1) a2) (coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)))) (k + 1))))
          (K.neg (K.mul (K.mul (K.mul (K.mul d1 d1) d2) d2) (coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)))) k))) := by
  rw [LibHeckeGL34.gl4_rec K N k h, ell_rs_c1, ell_rs_c2, ell_rs_c3, ell_rs_c4]

end LibEllSym3RS

#print axioms LibEllSym3RS.ell_s3_rec
#print axioms LibEllSym3RS.ell_rs_rec

#print axioms LibEllSym3RS.ell_s3_c1
#print axioms LibEllSym3RS.ell_s3_c2
#print axioms LibEllSym3RS.ell_s3_c3
#print axioms LibEllSym3RS.ell_s3_c4
#print axioms LibEllSym3RS.ell_rs_c1
#print axioms LibEllSym3RS.ell_rs_c2
#print axioms LibEllSym3RS.ell_rs_c3
#print axioms LibEllSym3RS.ell_rs_c4
