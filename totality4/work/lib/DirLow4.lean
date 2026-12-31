/-
  lib/DirLow4.lean — T46 shared library, cycle 799 (G744, G745): a(p⁴) and the Sym² local coefficients of an elliptic curve.

    a_four       [X⁴] det(I − X·ιM)⁻¹ = c₁⁴ − 3c₁²c₂ + c₂² + 2c₁c₃ − c₄      (any n×n)
    ell_s2_c1    A = comp(a, d): c₁(Sym²A) = a² − d;  ell_s2_c2: c₂ = d(a² − d);  ell_s2_c3: c₃ = d³
  Lean 4 core only, no axioms.
-/
import lib.DirLow3

namespace LibDirLow4
open DetChain LibRing LibNewton LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

/-- **a(p⁴) = c₁⁴ − 3c₁²c₂ + c₂² + 2c₁c₃ − c₄.** -/
theorem a_four (N n : Nat) (h4 : 4 ≤ N) (M : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N n M)) 4
      = K.add (K.add (K.add (K.add (K.mul (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)) (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)))
          (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)) (LibCharPolyC.c K 2 n M)))))
          (K.mul (LibCharPolyC.c K 2 n M) (LibCharPolyC.c K 2 n M)))
          (K.mul (K.add K.one K.one) (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 3 n M)))) (K.neg (LibCharPolyC.c K 4 n M)) := by
  have h := hecke_rec K N n 4 h4 M
  have h0 : coeff K N (tinv K N (Dm K N n M)) 0 = K.one := by
    have := hecke_rec K N n 0 (Nat.zero_le N) M
    have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 0
        = K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 0) := rfl
    rw [e, LibCharPolyC.c0] at this
    have this' : K.mul (K.mul K.one K.one) (coeff K N (tinv K N (Dm K N n M)) 0) = K.one := this
    lib_lc K [this'] [K.one]
  have h1 := LibDirLow.a_one K N n (Nat.le_trans (by decide) h4) M
  have h2 := LibDirLow.a_two K N n (Nat.le_trans (by decide) h4) M
  have h3 := LibDirLow3.a_three K N n (Nat.le_trans (by decide) h4) M
  have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M))) 4
      = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (coeff K N (tinv K N (Dm K N n M)) 4))
          (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 n M)) (coeff K N (tinv K N (Dm K N n M)) 3))
            (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 n M)) (coeff K N (tinv K N (Dm K N n M)) 2))
              (K.add (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 n M)) (coeff K N (tinv K N (Dm K N n M)) 1))
                (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 4 n M))
                  (coeff K N (tinv K N (Dm K N n M)) 0))))) := rfl
  rw [e, LibCharPolyC.c0, h0, h1, h2, h3] at h
  generalize LibCharPolyC.c K 1 n M = c1 at h ⊢; generalize LibCharPolyC.c K 2 n M = c2 at h ⊢
  generalize LibCharPolyC.c K 3 n M = c3 at h ⊢; generalize LibCharPolyC.c K 4 n M = c4 at h ⊢
  generalize coeff K N (tinv K N (Dm K N n M)) 4 = a4 at h ⊢
  have h' : K.add (K.mul (K.mul K.one K.one) a4) (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) c1)
      (K.add (K.add (K.mul (K.mul c1 c1) c1) (K.neg (K.mul (K.add K.one K.one) (K.mul c1 c2)))) c3))
      (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) c2) (K.add (K.mul c1 c1) (K.neg c2)))
        (K.add (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) c3) c1)
          (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) c4) K.one)))) = K.zero := h
  lib_lc K [h'] [K.one]

variable (a d : R)

theorem ell_s2_c1 : LibCharPolyC.c K 1 3 (LibSym2.s2 K (LibEllL.comp K a d)) = K.add (K.mul a a) (K.neg d) := by
  rw [LibSym2CoefTP.s2_c1]
  show K.add (K.mul (K.add a K.zero) (K.add a K.zero)) (K.neg (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))) = _
  lib_ring

theorem ell_s2_c2 : LibCharPolyC.c K 2 3 (LibSym2.s2 K (LibEllL.comp K a d)) = K.mul d (K.add (K.mul a a) (K.neg d)) := by
  rw [LibSym2CoefTP.s2_c2]
  show K.mul (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)))
    (K.add (K.mul (K.add a K.zero) (K.add a K.zero)) (K.neg (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))))) = _
  lib_ring

theorem ell_s2_c3 : LibCharPolyC.c K 3 3 (LibSym2.s2 K (LibEllL.comp K a d)) = K.mul (K.mul d d) d := by
  rw [LibSym2CoefTP.s2_c3]
  show K.mul (K.mul (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))) (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))))
    (K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one))) = _
  lib_ring

end LibDirLow4

#print axioms LibDirLow4.a_four
#print axioms LibDirLow4.ell_s2_c1
#print axioms LibDirLow4.ell_s2_c3

#print axioms LibDirLow4.ell_s2_c2
