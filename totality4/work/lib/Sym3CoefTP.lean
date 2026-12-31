/-
  lib/Sym3CoefTP.lean — T46 shared library, cycle 797 (G738): characteristic coefficients of Sym³ (any 2×2, any commutative ring).

    Dm_s3          det(I − X·ι Sym³A) = P4(e₁, e₂, e₃, e₄)  (Sym3Euler in TP 4)
    s3_c1 … s3_c4  c₁ = t³ − 2td, c₂ = dt⁴ − 3t²d² + 2d³, c₃ = d³(t³ − 2td), c₄ = d⁶
  Lean 4 core only, no axioms.
-/
import lib.TensorCoefTP
import lib.Sym3Euler

namespace LibSym3CoefTP
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibSym3 LibTensorCoefTP

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem Dm_s3 : LibTPDirichlet.Dm K 4 4 (s3 K A) = P4 K 4 (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  refine Eq.trans (LibDet.det_ext (tpR K 4) 4 _ (LibSym3Euler.im4 (tpR K 4) (fun i j => iota K 4 (A i j)) (X K 4)) (fun i j _ _ => ?_)) ?_
  · exact congrArg (fun z => (tpR K 4).add (LibDet.idM (tpR K 4) i j) ((tpR K 4).neg ((tpR K 4).mul (X K 4) z)))
      (LibCharSymConj.iota_s3 K 4 A i j)
  · rw [LibSym3Euler.det_sym3_euler]
    unfold P4
    repeat (first | rw [iota_mul K 4] | rw [iota_add K 4] | rw [iota_neg K 4] | rw [iota_one K 4])
    generalize iota K 4 (A 0 0) = p; generalize iota K 4 (A 0 1) = q; generalize iota K 4 (A 1 0) = r'
    generalize iota K 4 (A 1 1) = s; generalize X K 4 = x; generalize tpR K 4 = T; lib_ring

theorem sgc (k : Nat) (hk : k ≤ 4) : K.mul (LibDet.sg K k) (LibCharPolyC.c K k 4 (s3 K A))
    = coeff K 4 (P4 K 4 (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) k := by
  rw [← Dm_s3, LibTPHecke.coeff_char_all K 4 4 k hk]

theorem s3_c1 : LibCharPolyC.c K 1 4 (s3 K A) = (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) := by
  have h := sgc K A 1 (by decide)
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 1 (by decide)] at h
  have e : LibCharPolyC.c K 1 4 (s3 K A) = K.mul (K.mul K.one (K.neg K.one)) (K.mul (LibDet.sg K 1) (LibCharPolyC.c K 1 4 (s3 K A))) := by
    show _ = K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one (K.neg K.one)) _); generalize LibCharPolyC.c K 1 4 (s3 K A) = v; lib_ring
  rw [e, h]
  rw [show dj K 1 1 = K.one from rfl,show dj K 2 1 = K.zero from rfl,show dj K 3 1 = K.zero from rfl,show dj K 4 1 = K.zero from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem s3_c2 : LibCharPolyC.c K 2 4 (s3 K A) = (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) := by
  have h := sgc K A 2 (by decide)
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 2 (by decide)] at h
  have e : LibCharPolyC.c K 2 4 (s3 K A) = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 2) (LibCharPolyC.c K 2 4 (s3 K A))) := by
    show _ = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 2 4 (s3 K A) = v; lib_ring
  rw [e, h]
  rw [show dj K 1 2 = K.zero from rfl,show dj K 2 2 = K.one from rfl,show dj K 3 2 = K.zero from rfl,show dj K 4 2 = K.zero from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem s3_c3 : LibCharPolyC.c K 3 4 (s3 K A) = (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) := by
  have h := sgc K A 3 (by decide)
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 3 (by decide)] at h
  have e : LibCharPolyC.c K 3 4 (s3 K A) = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 3) (LibCharPolyC.c K 3 4 (s3 K A))) := by
    show _ = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 3 4 (s3 K A) = v; lib_ring
  rw [e, h]
  rw [show dj K 1 3 = K.zero from rfl,show dj K 2 3 = K.zero from rfl,show dj K 3 3 = K.one from rfl,show dj K 4 3 = K.zero from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem s3_c4 : LibCharPolyC.c K 4 4 (s3 K A) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  have h := sgc K A 4 (by decide)
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 4 (by decide)] at h
  have e : LibCharPolyC.c K 4 4 (s3 K A) = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 4) (LibCharPolyC.c K 4 4 (s3 K A))) := by
    show _ = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 4 4 (s3 K A) = v; lib_ring
  rw [e, h]
  rw [show dj K 1 4 = K.zero from rfl,show dj K 2 4 = K.zero from rfl,show dj K 3 4 = K.zero from rfl,show dj K 4 4 = K.one from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

end LibSym3CoefTP

#print axioms LibSym3CoefTP.s3_c1
#print axioms LibSym3CoefTP.s3_c2
#print axioms LibSym3CoefTP.s3_c3
#print axioms LibSym3CoefTP.s3_c4

#print axioms LibSym3CoefTP.Dm_s3
#print axioms LibSym3CoefTP.sgc
