/-
  lib/EllSym2Global.lean — T46 shared library, cycle 817 (G777): prime-power recursion for the symmetric-square L-function of an elliptic curve (global form).

  If for each prime a_p (and d_p = p) the value of f at p^j is [X^j] det(I − X·ι Sym²comp(a_p, d_p))⁻¹ (all N ≥ j), then
    ell_s2_pp1    f(p) = a_p² − d_p          (= first coefficient of a(p²) − ...)
    ell_s2_glob   f(p^{k+3}) = (a_p² − d_p)f(p^{k+2}) − d_p(a_p² − d_p)f(p^{k+1}) + d_p³f(p^k)
  Lean 4 core only, no axioms.
-/
import lib.HeckeGLn

namespace LibEllSym2Global
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R) (a d : R) (f : Nat → R) (p : Nat)
  (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 3 (LibSym2.s2 K (LibEllL.comp K a d)))) j)

include hfl in
theorem ell_s2_pp1 : f (p ^ 1) = K.add (K.mul a a) (K.neg d) := by
  rw [hfl 1 1 (Nat.le_refl 1), LibDirLow.a_one K 1 3 (Nat.le_refl 1), LibDirLow4.ell_s2_c1]

include hfl in
/-- **Global symmetric-square recursion.** -/
theorem ell_s2_glob (k : Nat) :
    f (p ^ (k + 3)) = K.add (K.add (K.mul (K.add (K.mul a a) (K.neg d)) (f (p ^ (k + 2))))
      (K.neg (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (f (p ^ (k + 1)))))) (K.mul (K.mul (K.mul d d) d) (f (p ^ k))) := by
  rw [hfl (k + 3) (k + 3) (Nat.le_refl _), hfl (k + 2) (k + 3) (Nat.le_succ _), hfl (k + 1) (k + 3) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)),
    hfl k (k + 3) (Nat.le_add_right k 3)]
  exact LibHeckeGL34.ell_s2_rec K (k + 3) k (Nat.le_refl _) a d

end LibEllSym2Global

#print axioms LibEllSym2Global.ell_s2_glob

#print axioms LibEllSym2Global.ell_s2_pp1
