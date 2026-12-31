/-
  lib/TensorCoefTP.lean — T46 shared library, cycle 796 (G735): characteristic coefficients of A⊗B (any two 2×2) — the Rankin–Selberg GL2×GL2 local factor.

    P4, coeff_P4    coefficients of 1 − ι(c₁)X + ι(c₂)X² − ι(c₃)X³ + ι(c₄)X⁴
    Dm_k4           det(I − X·ι(A⊗B)) = P4 (TensorEuler in TP 4)
    k4_c1 … k4_c4   c₁ = t₁t₂, c₂ = d₂t₁² + d₁t₂² − 2d₁d₂, c₃ = d₁d₂t₁t₂, c₄ = d₁²d₂²
  Lean 4 core only, no axioms.
-/
import lib.DirLow
import lib.TensorEuler

namespace LibTensorCoefTP
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv

variable {R : Type} (K : CRing R)

def P4 (N : Nat) (c1 c2 c3 c4 : R) : TP R N :=
  (tpR K N).add ((tpR K N).add ((tpR K N).add ((tpR K N).add (tpR K N).one ((tpR K N).neg ((tpR K N).mul (iota K N c1) (pw (tpR K N) (X K N) 1))))
    ((tpR K N).mul (iota K N c2) (pw (tpR K N) (X K N) 2))) ((tpR K N).neg ((tpR K N).mul (iota K N c3) (pw (tpR K N) (X K N) 3))))
    ((tpR K N).mul (iota K N c4) (pw (tpR K N) (X K N) 4))

theorem coeff_P4 (N : Nat) (c1 c2 c3 c4 : R) (k : Nat) (hk : k ≤ N) :
    coeff K N (P4 K N c1 c2 c3 c4) k
      = K.add (K.add (K.add (K.add (dl K K.one k) (K.neg (K.mul c1 (dj K 1 k)))) (K.mul c2 (dj K 2 k))) (K.neg (K.mul c3 (dj K 3 k))))
          (K.mul c4 (dj K 4 k)) := by
  unfold P4
  rw [coeff_add K N _ _ k hk, coeff_add K N _ _ k hk, coeff_add K N _ _ k hk, coeff_add K N _ _ k hk,
    LibSym2CoefTP.coeff_neg K N _ k hk, LibSym2CoefTP.coeff_neg K N _ k hk,
    coeff_iota_mul K N _ _ k hk, coeff_iota_mul K N _ _ k hk, coeff_iota_mul K N _ _ k hk, coeff_iota_mul K N _ _ k hk,
    coeff_X_pow K N 1 k hk, coeff_X_pow K N 2 k hk, coeff_X_pow K N 3 k hk, coeff_X_pow K N 4 k hk]
  show K.add (K.add (K.add (K.add (coeff K N (build N (dl K K.one)) k) _) _) _) _ = _
  rw [coeff_build K N _ k hk]

variable (A B : Nat → Nat → R)

theorem Dm_k4 : LibTPDirichlet.Dm K 4 4 (LibKronDet.k4 K A B) = P4 K 4 (K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1))) (K.add (K.add (K.mul (K.mul (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (B 0 0) (B 1 1))) (K.add (B 0 0) (B 1 1)))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.add (A 0 0) (A 1 1))) (K.add (B 0 0) (B 1 1))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) := by
  refine Eq.trans (LibDet.det_ext (tpR K 4) 4 _ (LibTensorEuler.imk (tpR K 4) (fun i j => iota K 4 (A i j)) (fun i j => iota K 4 (B i j)) (X K 4))
    (fun i j _ _ => ?_)) ?_
  · exact congrArg (fun z => (tpR K 4).add (LibDet.idM (tpR K 4) i j) ((tpR K 4).neg ((tpR K 4).mul (X K 4) z))) (iota_mul K 4 _ _)
  · rw [LibTensorEuler.det_tensor_euler]
    unfold P4
    repeat (first | rw [iota_mul K 4] | rw [iota_add K 4] | rw [iota_neg K 4] | rw [iota_one K 4])
    generalize iota K 4 (A 0 0) = a0; generalize iota K 4 (A 0 1) = a1; generalize iota K 4 (A 1 0) = a2
    generalize iota K 4 (A 1 1) = a3; generalize iota K 4 (B 0 0) = b0; generalize iota K 4 (B 0 1) = b1
    generalize iota K 4 (B 1 0) = b2; generalize iota K 4 (B 1 1) = b3; generalize X K 4 = x; generalize tpR K 4 = T; lib_ring

theorem sgc (k : Nat) (hk : k ≤ 4) : K.mul (LibDet.sg K k) (LibCharPolyC.c K k 4 (LibKronDet.k4 K A B))
    = coeff K 4 (P4 K 4 (K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1))) (K.add (K.add (K.mul (K.mul (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (B 0 0) (B 1 1))) (K.add (B 0 0) (B 1 1)))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.add (A 0 0) (A 1 1))) (K.add (B 0 0) (B 1 1))) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))))) k := by
  rw [← Dm_k4, LibTPHecke.coeff_char_all K 4 4 k hk]

theorem k4_c1 : LibCharPolyC.c K 1 4 (LibKronDet.k4 K A B) = (K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1))) := by
  have h := sgc K A B 1 (by decide)
  rw [coeff_P4 K 4 _ _ _ _ 1 (by decide)] at h
  have e : LibCharPolyC.c K 1 4 (LibKronDet.k4 K A B) = K.mul (K.mul K.one (K.neg K.one)) (K.mul (LibDet.sg K 1) (LibCharPolyC.c K 1 4 (LibKronDet.k4 K A B))) := by
    show _ = K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one (K.neg K.one)) _); generalize LibCharPolyC.c K 1 4 (LibKronDet.k4 K A B) = v; lib_ring
  rw [e, h]
  show K.mul (K.mul K.one (K.neg K.one)) (K.add (K.add (K.add (K.add (dl K K.one 1) (K.neg (K.mul _ (dj K 1 1)))) (K.mul _ (dj K 2 1))) (K.neg (K.mul _ (dj K 3 1)))) (K.mul _ (dj K 4 1))) = _
  rw [show dj K 1 1 = K.one from rfl,show dj K 2 1 = K.zero from rfl,show dj K 3 1 = K.zero from rfl,show dj K 4 1 = K.zero from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem k4_c2 : LibCharPolyC.c K 2 4 (LibKronDet.k4 K A B) = (K.add (K.add (K.mul (K.mul (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (B 0 0) (B 1 1))) (K.add (B 0 0) (B 1 1)))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))))) := by
  have h := sgc K A B 2 (by decide)
  rw [coeff_P4 K 4 _ _ _ _ 2 (by decide)] at h
  have e : LibCharPolyC.c K 2 4 (LibKronDet.k4 K A B) = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 2) (LibCharPolyC.c K 2 4 (LibKronDet.k4 K A B))) := by
    show _ = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 2 4 (LibKronDet.k4 K A B) = v; lib_ring
  rw [e, h]
  show K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.add (dl K K.one 2) (K.neg (K.mul _ (dj K 1 2)))) (K.mul _ (dj K 2 2))) (K.neg (K.mul _ (dj K 3 2)))) (K.mul _ (dj K 4 2))) = _
  rw [show dj K 1 2 = K.zero from rfl,show dj K 2 2 = K.one from rfl,show dj K 3 2 = K.zero from rfl,show dj K 4 2 = K.zero from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem k4_c3 : LibCharPolyC.c K 3 4 (LibKronDet.k4 K A B) = (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.add (A 0 0) (A 1 1))) (K.add (B 0 0) (B 1 1))) := by
  have h := sgc K A B 3 (by decide)
  rw [coeff_P4 K 4 _ _ _ _ 3 (by decide)] at h
  have e : LibCharPolyC.c K 3 4 (LibKronDet.k4 K A B) = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 3) (LibCharPolyC.c K 3 4 (LibKronDet.k4 K A B))) := by
    show _ = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 3 4 (LibKronDet.k4 K A B) = v; lib_ring
  rw [e, h]
  show K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.add (dl K K.one 3) (K.neg (K.mul _ (dj K 1 3)))) (K.mul _ (dj K 2 3))) (K.neg (K.mul _ (dj K 3 3)))) (K.mul _ (dj K 4 3))) = _
  rw [show dj K 1 3 = K.zero from rfl,show dj K 2 3 = K.zero from rfl,show dj K 3 3 = K.one from rfl,show dj K 4 3 = K.zero from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem k4_c4 : LibCharPolyC.c K 4 4 (LibKronDet.k4 K A B) = (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) := by
  have h := sgc K A B 4 (by decide)
  rw [coeff_P4 K 4 _ _ _ _ 4 (by decide)] at h
  have e : LibCharPolyC.c K 4 4 (LibKronDet.k4 K A B) = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 4) (LibCharPolyC.c K 4 4 (LibKronDet.k4 K A B))) := by
    show _ = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 4 4 (LibKronDet.k4 K A B) = v; lib_ring
  rw [e, h]
  show K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.add (dl K K.one 4) (K.neg (K.mul _ (dj K 1 4)))) (K.mul _ (dj K 2 4))) (K.neg (K.mul _ (dj K 3 4)))) (K.mul _ (dj K 4 4))) = _
  rw [show dj K 1 4 = K.zero from rfl,show dj K 2 4 = K.zero from rfl,show dj K 3 4 = K.zero from rfl,show dj K 4 4 = K.one from rfl]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

end LibTensorCoefTP

#print axioms LibTensorCoefTP.k4_c1
#print axioms LibTensorCoefTP.k4_c2
#print axioms LibTensorCoefTP.k4_c3
#print axioms LibTensorCoefTP.k4_c4

#print axioms LibTensorCoefTP.coeff_P4
#print axioms LibTensorCoefTP.Dm_k4
#print axioms LibTensorCoefTP.sgc
