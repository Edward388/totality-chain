/-
  lib/CGGen.lean — T46 shared library, cycle 493 (G151c): Clebsch–Gordan local factor for diagonalizable A.

  Any commutative ring, P, Q, A 2×2, PQ = I, D = PAQ diagonal (D₀₁ = D₁₀ = 0):
    detD          det D = det A
    scal_conj     P (cA) Q = c (PAQ)                                       (entrywise)
    cg_euler_gen  det(I − x(A⊗Sym²A)) = det(I − x Sym³A) · det(I − x·(det A)A)
  (KronConj.cg_conj_det + CGDiag.cg_euler (at D) + SymConj.s3_conj_det + SimInv.det_sim;
   local version of L(s, π ⊗ Sym²π) = L(s, Sym³π)·L(s, π ⊗ ω), for every diagonalizable Satake matrix.)
  Lean 4 core only, no axioms.
-/
import lib.KronConj

namespace LibCGGen
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibKronDetGen LibEulerSum LibSym2

variable {R : Type} (K : CRing R) (P Q A : Nat → Nat → R) (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)

include hPQ in
theorem detD : det K 2 (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) = det K 2 A := by
  have h1 : K.mul (det K 2 P) (det K 2 Q) = K.one := by
    rw [← LibDetMulSmall.det2_mul]; exact (det_ext K 2 _ _ hPQ).trans (det_ident K 2)
  refine Eq.trans (LibDetMulSmall.det2_mul K (mmul (toSemi K) 2 P A) Q) ?_
  have e := LibDetMulSmall.det2_mul K P A
  rw [e,
    show K.mul (K.mul (det K 2 P) (det K 2 A)) (det K 2 Q) = K.mul (det K 2 A) (K.mul (det K 2 P) (det K 2 Q)) by lib_ring, h1]
  lib_ring

theorem scal_conj (c : R) (i j : Nat) :
    mmul (toSemi K) 2 (mmul (toSemi K) 2 P (fun a b => K.mul c (A a b))) Q i j
      = K.mul c (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j) := by
  show K.add (K.mul (K.add (K.mul (P i 0) (K.mul c (A 0 0))) (K.add (K.mul (P i 1) (K.mul c (A 1 0))) K.zero)) (Q 0 j))
      (K.add (K.mul (K.add (K.mul (P i 0) (K.mul c (A 0 1))) (K.add (K.mul (P i 1) (K.mul c (A 1 1))) K.zero)) (Q 1 j)) K.zero)
    = K.mul c (K.add (K.mul (K.add (K.mul (P i 0) (A 0 0)) (K.add (K.mul (P i 1) (A 1 0)) K.zero)) (Q 0 j))
      (K.add (K.mul (K.add (K.mul (P i 0) (A 0 1)) (K.add (K.mul (P i 1) (A 1 1)) K.zero)) (Q 1 j)) K.zero))
  lib_ring

include hPQ in
/-- **D = PAQ diagonal ⇒ det(I − x(A⊗Sym²A)) = det(I − x Sym³A)·det(I − x(det A)A).** -/
theorem cg_euler_gen (h01 : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 1 = K.zero)
    (h10 : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero) (x : R) :
    det K (3 * 2) (imx K (fl 3 (kron K A (s2 K A))) x)
      = K.mul (det K 4 (imx K (LibSym3.s3 K A) x)) (det K 2 (imx K (fun i j => K.mul (det K 2 A) (A i j)) x)) := by
  let D := mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q
  rw [← LibKronConj.cg_conj_det K P Q A hPQ x]
  rw [LibCGDiag.cg_euler K D h01 h10 x]
  have e3 : det K 4 (LibSym3Euler.im4 K D x) = det K 4 (imx K (LibSym3.s3 K A) x) := LibSymConj.s3_conj_det K P Q A hPQ x
  rw [e3]
  apply congrArg (K.mul (det K 4 (imx K (LibSym3.s3 K A) x)))
  have hd : K.add (K.mul (D 0 0) (D 1 1)) (K.neg (K.mul (D 0 1) (D 1 0))) = det K 2 A := by
    have h := detD K P Q A hPQ
    rw [det_two K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)] at h
    exact h
  rw [hd]
  rw [← LibSimInv.det_sim K 2 P (fun a b => K.mul (det K 2 A) (A a b)) Q x hPQ]
  apply det_ext K 2; intro i j _ _
  show K.add (idM K i j) (K.neg (K.mul x (K.mul (det K 2 A) (D i j))))
    = K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) 2 (mmul (toSemi K) 2 P (fun a b => K.mul (det K 2 A) (A a b))) Q i j)))
  rw [scal_conj K P Q A (det K 2 A) i j]

end LibCGGen

#print axioms LibCGGen.detD
#print axioms LibCGGen.scal_conj
#print axioms LibCGGen.cg_euler_gen
