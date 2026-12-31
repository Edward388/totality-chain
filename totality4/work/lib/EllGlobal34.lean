/-
  lib/EllGlobal34.lean — T46 shared library, cycle 831 (G813): prime-power recursion for Sym³·RS of elliptic curves (global form).

  If f(p^j) equals the TP inverse coefficient for all N ≥ j (as in EllSym2Global):
    ell_s3_glob   f(p^{k+4}) = e₁f(p^{k+3}) − e₂f(p^{k+2}) + e₃f(p^{k+1}) − e₄f(p^k)   (Sym³ comp(a, d))
    ell_rs_glob   RS version for two elliptic curves
  Lean 4 core only, no axioms.
-/
import lib.EllSym3RS

namespace LibEllGlobal34
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet LibEllL

variable {R : Type} (K : CRing R)

theorem glob4 (M : Nat → Nat → R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 4 M)) j) (k : Nat) :
    f (p ^ (k + 4)) = K.add (K.add (K.add (K.mul (LibCharPolyC.c K 1 4 M) (f (p ^ (k + 3))))
      (K.neg (K.mul (LibCharPolyC.c K 2 4 M) (f (p ^ (k + 2)))))) (K.mul (LibCharPolyC.c K 3 4 M) (f (p ^ (k + 1)))))
      (K.neg (K.mul (LibCharPolyC.c K 4 4 M) (f (p ^ k)))) := by
  rw [hfl (k + 4) (k + 4) (Nat.le_refl _), hfl (k + 3) (k + 4) (Nat.le_succ _),
    hfl (k + 2) (k + 4) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)),
    hfl (k + 1) (k + 4) (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))),
    hfl k (k + 4) (Nat.le_add_right k 4)]
  exact LibHeckeGL34.gl4_rec K (k + 4) k (Nat.le_refl _) M

/-- **Global Sym³ recursion.** -/
theorem ell_s3_glob (a d : R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 4 (LibSym3.s3 K (comp K a d)))) j) (k : Nat) :
    f (p ^ (k + 4)) = K.add (K.add (K.add (K.mul (LibCharPolyC.c K 1 4 (LibSym3.s3 K (comp K a d))) (f (p ^ (k + 3))))
      (K.neg (K.mul (LibCharPolyC.c K 2 4 (LibSym3.s3 K (comp K a d))) (f (p ^ (k + 2))))))
      (K.mul (LibCharPolyC.c K 3 4 (LibSym3.s3 K (comp K a d))) (f (p ^ (k + 1)))))
      (K.neg (K.mul (LibCharPolyC.c K 4 4 (LibSym3.s3 K (comp K a d))) (f (p ^ k)))) :=
  glob4 K _ f p hfl k

/-- **Global RS recursion (two elliptic curves).** -/
theorem ell_rs_glob (a1 d1 a2 d2 : R) (f : Nat → R) (p : Nat)
    (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2)))) j) (k : Nat) :
    f (p ^ (k + 4)) = K.add (K.add (K.add (K.mul (LibCharPolyC.c K 1 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2))) (f (p ^ (k + 3))))
      (K.neg (K.mul (LibCharPolyC.c K 2 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2))) (f (p ^ (k + 2))))))
      (K.mul (LibCharPolyC.c K 3 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2))) (f (p ^ (k + 1)))))
      (K.neg (K.mul (LibCharPolyC.c K 4 4 (LibKronDet.k4 K (comp K a1 d1) (comp K a2 d2))) (f (p ^ k)))) :=
  glob4 K _ f p hfl k

end LibEllGlobal34

#print axioms LibEllGlobal34.ell_s3_glob
#print axioms LibEllGlobal34.ell_rs_glob

#print axioms LibEllGlobal34.glob4
