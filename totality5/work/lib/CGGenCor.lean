/-
  lib/CGGenCor.lean — T46 shared library, cycle 548 (G244, G245, G246): corollaries of general Clebsch–Gordan.

  Any commutative ring, A any 2×2, d = det A:
    cg_gen_swap   L(Sym²A ⊗ A) = L(Sym³A)·L(d·A)                       (kron_comm_euler + CGGen2)
    cg_gen_twist  L(cA ⊗ Sym²(cA))(x) = L(A ⊗ Sym²A)(c³x)              (SymScale.s2_smul + TwistLocal)
    cg_det        det(A ⊗ Sym²A) = d⁹                                   (det_conj_gen + DetBlock + Sym3.det_s3)
  Lean 4 core only, no axioms.
-/
import lib.CGGen2
import lib.KronDsumR

namespace LibCGGenCor
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibDivModOwn LibSym2 LibSym3 LibCGGen2

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **L(Sym²A ⊗ A) = L(Sym³A) L(det A·A).** -/
theorem cg_gen_swap (x : R) :
    det K (3 * 2) (imx K (fl 2 (kron K (s2 K A) A)) x)
      = K.mul (det K 4 (imx K (s3 K A) x)) (det K 2 (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) x)) :=
  (LibKronDsumR.kron_comm_euler K 1 2 A (s2 K A) x).symm.trans (cg_gen K A x)

/-- **L(cA ⊗ Sym²(cA))(x) = L(A ⊗ Sym²A)(c³x).** -/
theorem cg_gen_twist (c x : R) :
    det K (2 * 3) (imx K (fl 3 (kron K (fun a b => K.mul c (A a b)) (s2 K (fun a b => K.mul c (A a b))))) x)
      = det K (2 * 3) (imx K (fl 3 (kron K A (s2 K A))) (K.mul (K.mul (K.mul c c) c) x)) := by
  rw [← LibTwistLocal.twist_euler]
  exact det_ext K _ _ _ (fun p q _ _ => by
    show K.add (idM K p q) (K.neg (K.mul x (K.mul (K.mul c (A (dm 3 p).1 (dm 3 q).1))
        (s2 K (fun a b => K.mul c (A a b)) (dm 3 p).2 (dm 3 q).2)))) = _
    rw [LibSymScale.s2_smul K A c _ _ (dm_inv 2 p).2 (dm_inv 2 q).2]
    show _ = K.add (idM K p q) (K.neg (K.mul x (K.mul (K.mul (K.mul c c) c) (K.mul (A (dm 3 p).1 (dm 3 q).1) (s2 K A (dm 3 p).2 (dm 3 q).2)))))
    generalize idM K p q = I; generalize A (dm 3 p).1 (dm 3 q).1 = a; generalize s2 K A (dm 3 p).2 (dm 3 q).2 = s
    lib_ring)

/-- **det(A ⊗ Sym²A) = (det A)⁹.** -/
theorem cg_det : det K (2 * 3) (fl 3 (kron K A (s2 K A))) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  show det K 6 (M6 K A) = _
  rw [← LibDiagLocalGen.det_conj_gen K 6 (M6 K A) (Pm K) (Qm K) (pq K)]
  show det K (2 + 4) (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K)) = _
  rw [LibDetBlock.det_block K 4 2 _ (conj_low K A)]
  have e1 : det K 2 (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K)) = det K 2 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) :=
    det_ext K 2 _ _ (fun i j hi hj => conj_tl K A i j hi hj)
  have e2 : det K 4 (fun i j => mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) (2 + i) (2 + j)) = det K 4 (s3 K A) :=
    det_ext K 4 _ _ (fun i j hi hj => conj_br K A i j hi hj)
  rw [e1, e2, det_s3, LibDet.det_two]
  unfold det2; lib_ring

end LibCGGenCor

#print axioms LibCGGenCor.cg_gen_swap
#print axioms LibCGGenCor.cg_gen_twist
#print axioms LibCGGenCor.cg_det
