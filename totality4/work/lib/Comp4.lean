/-
  lib/Comp4.lean — T46 shared library, cycle 805 (G750): 4×4 companion matrix — any quartic local factor 1 − c₁x + c₂x² − c₃x³ + c₄x⁴.

    comp4 c₁ c₂ c₃ c₄   first row (c₁, −c₂, c₃, −c₄), 1 on the subdiagonal
    Dm_comp4            det(I − X·ι comp4) = P4(c₁, c₂, c₃, c₄)   (TP 4)
    comp4_c1 … c4       c_k(comp4) = c_k
  Lean 4 core only, no axioms.
-/
import lib.DirRSSelf
import lib.Det4

namespace LibComp4
open DetChain LibRing LibNewton LibTPoly LibTPChar LibTPInv LibTensorCoefTP

variable {R : Type} (K : CRing R) (c1 c2 c3 c4 : R)

def comp4 : Nat → Nat → R := fun i j =>
  cond (Nat.beq i 0) (cond (Nat.beq j 0) c1 (cond (Nat.beq j 1) (K.neg c2) (cond (Nat.beq j 2) c3 (K.neg c4))))
    (cond (Nat.beq j (i - 1)) K.one K.zero)

theorem Dm_comp4 : LibTPDirichlet.Dm K 4 4 (comp4 K c1 c2 c3 c4) = P4 K 4 c1 c2 c3 c4 := by
  show LibDet.det (tpR K 4) 4 _ = _
  rw [LibDet4.det_four]; unfold LibDet4.det4f LibEulerSum.imx; dsimp only
  rw [show iota K 4 (comp4 K c1 c2 c3 c4 0 0) = iota K 4 c1 from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 0 1) = iota K 4 (K.neg c2) from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 0 2) = iota K 4 c3 from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 0 3) = iota K 4 (K.neg c4) from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 1 0) = iota K 4 K.one from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 1 1) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 1 2) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 1 3) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 2 0) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 2 1) = iota K 4 K.one from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 2 2) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 2 3) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 3 0) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 3 1) = iota K 4 K.zero from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 3 2) = iota K 4 K.one from rfl, show iota K 4 (comp4 K c1 c2 c3 c4 3 3) = iota K 4 K.zero from rfl, show LibDet.idM (tpR K 4) 0 0 = (tpR K 4).one from rfl, show LibDet.idM (tpR K 4) 0 1 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 0 2 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 0 3 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 1 0 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 1 1 = (tpR K 4).one from rfl, show LibDet.idM (tpR K 4) 1 2 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 1 3 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 2 0 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 2 1 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 2 2 = (tpR K 4).one from rfl, show LibDet.idM (tpR K 4) 2 3 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 3 0 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 3 1 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 3 2 = (tpR K 4).zero from rfl, show LibDet.idM (tpR K 4) 3 3 = (tpR K 4).one from rfl]
  unfold P4; rw [iota_neg K 4, iota_neg K 4, iota_one K 4, iota_zero K 4]
  generalize iota K 4 c1 = a; generalize iota K 4 c2 = b; generalize iota K 4 c3 = c; generalize iota K 4 c4 = e
  generalize X K 4 = x; generalize tpR K 4 = T; lib_ring

theorem comp4_c1 : LibCharPolyC.c K 1 4 (comp4 K c1 c2 c3 c4) = c1 := by
  have h := (LibTPHecke.coeff_char_all K 4 4 1 (by decide) (comp4 K c1 c2 c3 c4)).symm.trans
    (congrArg (fun T => coeff K 4 T 1) (Dm_comp4 K c1 c2 c3 c4))
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 1 (by decide)] at h
  rw [show dj K 1 1 = K.one from rfl,show dj K 2 1 = K.zero from rfl,show dj K 3 1 = K.zero from rfl,show dj K 4 1 = K.zero from rfl] at h
  have e : LibCharPolyC.c K 1 4 (comp4 K c1 c2 c3 c4) = K.mul (K.mul K.one (K.neg K.one)) (K.mul (LibDet.sg K 1) (LibCharPolyC.c K 1 4 (comp4 K c1 c2 c3 c4))) := by
    show _ = K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one (K.neg K.one)) _); generalize LibCharPolyC.c K 1 4 (comp4 K c1 c2 c3 c4) = v; lib_ring
  rw [e, h]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem comp4_c2 : LibCharPolyC.c K 2 4 (comp4 K c1 c2 c3 c4) = c2 := by
  have h := (LibTPHecke.coeff_char_all K 4 4 2 (by decide) (comp4 K c1 c2 c3 c4)).symm.trans
    (congrArg (fun T => coeff K 4 T 2) (Dm_comp4 K c1 c2 c3 c4))
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 2 (by decide)] at h
  rw [show dj K 1 2 = K.zero from rfl,show dj K 2 2 = K.one from rfl,show dj K 3 2 = K.zero from rfl,show dj K 4 2 = K.zero from rfl] at h
  have e : LibCharPolyC.c K 2 4 (comp4 K c1 c2 c3 c4) = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 2) (LibCharPolyC.c K 2 4 (comp4 K c1 c2 c3 c4))) := by
    show _ = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 2 4 (comp4 K c1 c2 c3 c4) = v; lib_ring
  rw [e, h]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem comp4_c3 : LibCharPolyC.c K 3 4 (comp4 K c1 c2 c3 c4) = c3 := by
  have h := (LibTPHecke.coeff_char_all K 4 4 3 (by decide) (comp4 K c1 c2 c3 c4)).symm.trans
    (congrArg (fun T => coeff K 4 T 3) (Dm_comp4 K c1 c2 c3 c4))
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 3 (by decide)] at h
  rw [show dj K 1 3 = K.zero from rfl,show dj K 2 3 = K.zero from rfl,show dj K 3 3 = K.one from rfl,show dj K 4 3 = K.zero from rfl] at h
  have e : LibCharPolyC.c K 3 4 (comp4 K c1 c2 c3 c4) = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 3) (LibCharPolyC.c K 3 4 (comp4 K c1 c2 c3 c4))) := by
    show _ = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 3 4 (comp4 K c1 c2 c3 c4) = v; lib_ring
  rw [e, h]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

theorem comp4_c4 : LibCharPolyC.c K 4 4 (comp4 K c1 c2 c3 c4) = c4 := by
  have h := (LibTPHecke.coeff_char_all K 4 4 4 (by decide) (comp4 K c1 c2 c3 c4)).symm.trans
    (congrArg (fun T => coeff K 4 T 4) (Dm_comp4 K c1 c2 c3 c4))
  rw [LibTensorCoefTP.coeff_P4 K 4 _ _ _ _ 4 (by decide)] at h
  rw [show dj K 1 4 = K.zero from rfl,show dj K 2 4 = K.zero from rfl,show dj K 3 4 = K.zero from rfl,show dj K 4 4 = K.one from rfl] at h
  have e : LibCharPolyC.c K 4 4 (comp4 K c1 c2 c3 c4) = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (LibDet.sg K 4) (LibCharPolyC.c K 4 4 (comp4 K c1 c2 c3 c4))) := by
    show _ = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) _); generalize LibCharPolyC.c K 4 4 (comp4 K c1 c2 c3 c4) = v; lib_ring
  rw [e, h]
  show K.mul _ (K.add (K.add (K.add (K.add K.zero _) _) _) _) = _
  lib_ring

end LibComp4

#print axioms LibComp4.Dm_comp4
#print axioms LibComp4.comp4_c4

#print axioms LibComp4.comp4_c1
#print axioms LibComp4.comp4_c2
#print axioms LibComp4.comp4_c3
