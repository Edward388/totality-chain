/-
  lib/CGCoefTP.lean — T46 shared library, cycle 802 (G743): characteristic coefficients of A ⊗ Sym²A (any 2×2, any commutative ring).

    Dm_cg       in TP N, det(I − X·ι(A⊗Sym²A)) = det(I − X·ι Sym³A) · det(I − X·ι(dA))     (CGGen2.cg_gen)
    c_cg        (−1)^k c_k(A⊗Sym²A) = Σ_{i+j=k} (−1)^i c_i(Sym³A) · (−1)^j c_j(dA)          (k ≤ N)
  Lean 4 core only, no axioms.
-/
import lib.Comp3
import lib.CGGen2

namespace LibCGCoefTP
open DetChain LibRing LibNewton LibTPoly LibTPChar LibTPInv LibTPDirichlet LibSym2 LibSym3 LibKron LibKronDetGen

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

abbrev dA : Nat → Nat → R := fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)

/-- **Clebsch–Gordan in TP.** -/
theorem Dm_cg (N : Nat) :
    Dm K N 6 (fl 3 (kron K A (s2 K A))) = (tpR K N).mul (Dm K N 4 (s3 K A)) (Dm K N 2 (dA K A)) := by
  have h := LibCGGen2.cg_gen (tpR K N) (fun i j => iota K N (A i j)) (X K N)
  refine Eq.trans (LibDet.det_ext (tpR K N) 6 _ (LibEulerSum.imx (tpR K N) (fl 3 (kron (tpR K N) (fun i j => iota K N (A i j))
      (s2 (tpR K N) (fun i j => iota K N (A i j))))) (X K N)) (fun p q _ _ => ?_)) ?_
  · exact congrArg (fun z => (tpR K N).add (LibDet.idM (tpR K N) p q) ((tpR K N).neg ((tpR K N).mul (X K N) z)))
      ((iota_mul K N _ _).trans (congrArg ((tpR K N).mul _) (LibCharSymConj.iota_s2 K N A _ _)))
  · refine h.trans ?_
    congr 1
    · exact LibDet.det_ext (tpR K N) 4 _ _ (fun i j _ _ =>
        congrArg (fun z => (tpR K N).add (LibDet.idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) z)))
          (LibCharSymConj.iota_s3 K N A i j).symm)
    · exact LibDet.det_ext (tpR K N) 2 _ _ (fun i j _ _ => by
        show (tpR K N).add _ ((tpR K N).neg ((tpR K N).mul (X K N) _))
          = (tpR K N).add _ ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N (K.mul _ (A i j)))))
        rw [iota_mul K N, iota_add K N, iota_neg K N, iota_mul K N, iota_mul K N])

/-- **Coefficients: (−1)^k c_k(A⊗Sym²A) = ((−1)^· c(Sym³A) ∗ (−1)^· c(dA))_k.** -/
theorem c_cg (N k : Nat) (hk : k ≤ N) :
    K.mul (LibDet.sg K k) (LibCharPolyC.c K k 6 (fl 3 (kron K A (s2 K A))))
      = cv K (fun i => K.mul (LibDet.sg K i) (LibCharPolyC.c K i 4 (s3 K A)))
          (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j 2 (dA K A))) k := by
  rw [← LibTPHecke.coeff_char_all K N 6 k hk]
  refine (congrArg (fun T => coeff K N T k) (Dm_cg K A N)).trans ?_
  show coeff K N ((tpR K N).mul _ _) k = _
  rw [coeff_mul K N _ _ k hk]
  exact LibTraceDet.cv_congr_le K k _ _ _ _ (fun i hi => LibTPHecke.coeff_char_all K N 4 i (Nat.le_trans hi hk) _)
    (fun j hj => LibTPHecke.coeff_char_all K N 2 j (Nat.le_trans hj hk) _)

end LibCGCoefTP

#print axioms LibCGCoefTP.Dm_cg
#print axioms LibCGCoefTP.c_cg
