/-
  lib/HeckeGL34.lean — T46 shared library, cycle 815 (G771–G773): GL3·GL4 Hecke recursions (any 3×3·4×4, any commutative ring).

  a_k = [X^k] det(I − X·ιM)⁻¹ (TP N, k + n ≤ N):
    gl3_rec   a_{k+3} = c₁a_{k+2} − c₂a_{k+1} + c₃a_k
    gl4_rec   a_{k+4} = c₁a_{k+3} − c₂a_{k+2} + c₃a_{k+1} − c₄a_k
    ell_s2_rec  elliptic curve Sym² (A = comp(a, d)): a_{k+3} = (a² − d)a_{k+2} − d(a² − d)a_{k+1} + d³a_k
  Lean 4 core only, no axioms.
-/
import lib.LinCombZ
import lib.DirLow4

namespace LibHeckeGL34
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

/-- **GL3 Hecke recursion.** -/
theorem gl3_rec (N k : Nat) (hk : k + 3 ≤ N) (M : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N 3 M)) (k + 3)
      = K.add (K.add (K.mul (LibCharPolyC.c K 1 3 M) (coeff K N (tinv K N (Dm K N 3 M)) (k + 2)))
          (K.neg (K.mul (LibCharPolyC.c K 2 3 M) (coeff K N (tinv K N (Dm K N 3 M)) (k + 1)))))
          (K.mul (LibCharPolyC.c K 3 3 M) (coeff K N (tinv K N (Dm K N 3 M)) k)) := by
  have h := hecke_rec K N 3 (k + 3) hk M
  generalize coeff K N (tinv K N (Dm K N 3 M)) = a at h ⊢
  have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j 3 M)) a (k + 3)
      = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 3 M)) (a (k + 3)))
          (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 3 M)) (a (k + 2)))
            (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 3 M)) (a (k + 1)))
              (cv K (fun j => K.mul (LibDet.sg K (j + 3)) (LibCharPolyC.c K (j + 3) 3 M)) a k))) := rfl
  rw [e, cv_ext K k _ (dl K (K.mul (LibDet.sg K 3) (LibCharPolyC.c K 3 3 M))) a a (fun j => by
      cases j with
      | zero => rfl
      | succ j =>
        show K.mul _ (LibCharPolyC.c K (j + 4) 3 M) = K.zero
        rw [LibCoefMult.c_vanish K 3 M (j + 4) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ j))))]
        generalize LibDet.sg K (j + 4) = s; lib_ring) (fun _ => rfl),
    cv_comm, cv_dl_r, LibCharPolyC.c0] at h
  have h' : K.add (K.mul (K.mul K.one K.one) (a (k + 3)))
      (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 3 M)) (a (k + 2)))
        (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 3 M)) (a (k + 1)))
          (K.mul (a k) (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 3 M))))) = K.zero := h
  lib_lc K [h'] [K.one]

/-- **GL4 Hecke recursion.** -/
theorem gl4_rec (N k : Nat) (hk : k + 4 ≤ N) (M : Nat → Nat → R) :
    coeff K N (tinv K N (Dm K N 4 M)) (k + 4)
      = K.add (K.add (K.add (K.mul (LibCharPolyC.c K 1 4 M) (coeff K N (tinv K N (Dm K N 4 M)) (k + 3)))
          (K.neg (K.mul (LibCharPolyC.c K 2 4 M) (coeff K N (tinv K N (Dm K N 4 M)) (k + 2)))))
          (K.mul (LibCharPolyC.c K 3 4 M) (coeff K N (tinv K N (Dm K N 4 M)) (k + 1))))
          (K.neg (K.mul (LibCharPolyC.c K 4 4 M) (coeff K N (tinv K N (Dm K N 4 M)) k))) := by
  have h := hecke_rec K N 4 (k + 4) hk M
  generalize coeff K N (tinv K N (Dm K N 4 M)) = a at h ⊢
  have e : cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j 4 M)) a (k + 4)
      = K.add (K.mul (K.mul K.one (LibCharPolyC.c K 0 4 M)) (a (k + 4)))
          (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 4 M)) (a (k + 3)))
            (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 4 M)) (a (k + 2)))
              (K.add (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 4 M)) (a (k + 1)))
                (cv K (fun j => K.mul (LibDet.sg K (j + 4)) (LibCharPolyC.c K (j + 4) 4 M)) a k)))) := rfl
  rw [e, cv_ext K k _ (dl K (K.mul (LibDet.sg K 4) (LibCharPolyC.c K 4 4 M))) a a (fun j => by
      cases j with
      | zero => rfl
      | succ j =>
        show K.mul _ (LibCharPolyC.c K (j + 5) 4 M) = K.zero
        rw [LibCoefMult.c_vanish K 4 M (j + 5) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ j)))))]
        generalize LibDet.sg K (j + 5) = s; lib_ring) (fun _ => rfl),
    cv_comm, cv_dl_r, LibCharPolyC.c0] at h
  have h' : K.add (K.mul (K.mul K.one K.one) (a (k + 4)))
      (K.add (K.mul (K.mul (K.mul K.one (K.neg K.one)) (LibCharPolyC.c K 1 4 M)) (a (k + 3)))
        (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 2 4 M)) (a (k + 2)))
          (K.add (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 3 4 M)) (a (k + 1)))
            (K.mul (a k) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (LibCharPolyC.c K 4 4 M)))))) = K.zero := h
  lib_lc K [h'] [K.one]

/-- **Elliptic curve Sym² recursion.** -/
theorem ell_s2_rec (N k : Nat) (hk : k + 3 ≤ N) (a d : R) :
    coeff K N (tinv K N (Dm K N 3 (LibSym2.s2 K (LibEllL.comp K a d)))) (k + 3)
      = K.add (K.add (K.mul (K.add (K.mul a a) (K.neg d)) (coeff K N (tinv K N (Dm K N 3 (LibSym2.s2 K (LibEllL.comp K a d)))) (k + 2)))
          (K.neg (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (coeff K N (tinv K N (Dm K N 3 (LibSym2.s2 K (LibEllL.comp K a d)))) (k + 1)))))
          (K.mul (K.mul (K.mul d d) d) (coeff K N (tinv K N (Dm K N 3 (LibSym2.s2 K (LibEllL.comp K a d)))) k)) := by
  rw [gl3_rec K N k hk, LibDirLow4.ell_s2_c1, LibDirLow4.ell_s2_c2, LibDirLow4.ell_s2_c3]

end LibHeckeGL34

#print axioms LibHeckeGL34.gl3_rec
#print axioms LibHeckeGL34.gl4_rec
#print axioms LibHeckeGL34.ell_s2_rec
