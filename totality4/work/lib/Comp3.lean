/-
  lib/Comp3.lean — T46 shared library, cycle 801 (G746): 3×3 companion matrix — every cubic local factor 1 − c₁x + c₂x² − c₃x³ comes from a matrix.

    comp3 c₁ c₂ c₃   [[c₁, −c₂, c₃], [1, 0, 0], [0, 1, 0]]
    Dm_comp3         det(I − X·ι comp3) = 1 − ι(c₁)X + ι(c₂)X² − ι(c₃)X³   (TP 3)
    comp3_c          c_k(comp3) = c_k   (k = 1, 2, 3)
  Lean 4 core only, no axioms.
-/
import lib.DirLow4
import lib.Det3

namespace LibComp3
open DetChain LibRing LibNewton LibTPoly LibTPChar LibTPInv LibSym2CoefTP

variable {R : Type} (K : CRing R) (c1 c2 c3 : R)

def comp3 : Nat → Nat → R := fun i j =>
  cond (Nat.beq i 0) (cond (Nat.beq j 0) c1 (cond (Nat.beq j 1) (K.neg c2) c3))
    (cond (Nat.beq i 1) (cond (Nat.beq j 0) K.one K.zero) (cond (Nat.beq j 1) K.one K.zero))

theorem Dm_comp3 : LibTPDirichlet.Dm K 3 3 (comp3 K c1 c2 c3) = P3 K 3 c1 c2 c3 := by
  show LibDet.det (tpR K 3) 3 _ = _
  rw [LibDet3.det_three]; unfold LibDet3.sarrus LibEulerSum.imx; dsimp only
  rw [show iota K 3 (comp3 K c1 c2 c3 0 0) = iota K 3 c1 from rfl, show iota K 3 (comp3 K c1 c2 c3 0 1) = iota K 3 (K.neg c2) from rfl, show iota K 3 (comp3 K c1 c2 c3 0 2) = iota K 3 c3 from rfl, show iota K 3 (comp3 K c1 c2 c3 1 0) = iota K 3 K.one from rfl, show iota K 3 (comp3 K c1 c2 c3 1 1) = iota K 3 K.zero from rfl, show iota K 3 (comp3 K c1 c2 c3 1 2) = iota K 3 K.zero from rfl, show iota K 3 (comp3 K c1 c2 c3 2 0) = iota K 3 K.zero from rfl, show iota K 3 (comp3 K c1 c2 c3 2 1) = iota K 3 K.one from rfl, show iota K 3 (comp3 K c1 c2 c3 2 2) = iota K 3 K.zero from rfl, show LibDet.idM (tpR K 3) 0 0 = (tpR K 3).one from rfl, show LibDet.idM (tpR K 3) 0 1 = (tpR K 3).zero from rfl, show LibDet.idM (tpR K 3) 0 2 = (tpR K 3).zero from rfl, show LibDet.idM (tpR K 3) 1 0 = (tpR K 3).zero from rfl, show LibDet.idM (tpR K 3) 1 1 = (tpR K 3).one from rfl, show LibDet.idM (tpR K 3) 1 2 = (tpR K 3).zero from rfl, show LibDet.idM (tpR K 3) 2 0 = (tpR K 3).zero from rfl, show LibDet.idM (tpR K 3) 2 1 = (tpR K 3).zero from rfl, show LibDet.idM (tpR K 3) 2 2 = (tpR K 3).one from rfl]
  unfold P3; rw [iota_neg K 3, iota_one K 3, iota_zero K 3]
  generalize iota K 3 c1 = a; generalize iota K 3 c2 = b; generalize iota K 3 c3 = c; generalize X K 3 = x
  generalize tpR K 3 = T; lib_ring

theorem comp3_c1 : LibCharPolyC.c K 1 3 (comp3 K c1 c2 c3) = c1 := by
  have h := (LibTPHecke.coeff_char_all K 3 3 1 (by decide) (comp3 K c1 c2 c3)).symm.trans
    (congrArg (fun T => coeff K 3 T 1) (Dm_comp3 K c1 c2 c3))
  rw [coeff_P3 K 3 _ _ _ 1 (by decide)] at h
  have h' : K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 3 (comp3 K c1 c2 c3))
      = K.add (K.add (K.add K.zero (K.neg (K.mul c1 K.one))) (K.mul c2 K.zero)) (K.neg (K.mul c3 K.zero)) := h
  lib_lc K [h'] [K.neg K.one]

theorem comp3_c2 : LibCharPolyC.c K 2 3 (comp3 K c1 c2 c3) = c2 := by
  have h := (LibTPHecke.coeff_char_all K 3 3 2 (by decide) (comp3 K c1 c2 c3)).symm.trans
    (congrArg (fun T => coeff K 3 T 2) (Dm_comp3 K c1 c2 c3))
  rw [coeff_P3 K 3 _ _ _ 2 (by decide)] at h
  have h' : K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 3 (comp3 K c1 c2 c3))
      = K.add (K.add (K.add K.zero (K.neg (K.mul c1 K.zero))) (K.mul c2 K.one)) (K.neg (K.mul c3 K.zero)) := h
  lib_lc K [h'] [K.one]

theorem comp3_c3 : LibCharPolyC.c K 3 3 (comp3 K c1 c2 c3) = c3 := by
  have h := (LibTPHecke.coeff_char_all K 3 3 3 (by decide) (comp3 K c1 c2 c3)).symm.trans
    (congrArg (fun T => coeff K 3 T 3) (Dm_comp3 K c1 c2 c3))
  rw [coeff_P3 K 3 _ _ _ 3 (by decide)] at h
  have h' : K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 3 (comp3 K c1 c2 c3))
      = K.add (K.add (K.add K.zero (K.neg (K.mul c1 K.zero))) (K.mul c2 K.zero)) (K.neg (K.mul c3 K.one)) := h
  lib_lc K [h'] [K.neg K.one]

end LibComp3

#print axioms LibComp3.Dm_comp3
#print axioms LibComp3.comp3_c2

#print axioms LibComp3.comp3_c1
#print axioms LibComp3.comp3_c3
