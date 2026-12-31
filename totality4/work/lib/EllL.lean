/-
  lib/EllL.lean — T46 shared library, cycle 793 (G728–G732): Dirichlet coefficients of the elliptic curve L-function (good and bad primes).

    comp a d        companion matrix [[a, −d], [1, 0]];  comp_tr (tr = a), comp_det (det = d)
    chi2, chi3      χ₂(a, d) = a² − d, χ₃(a, d) = a³ − 2ad
    ell_pp          good prime: A_p = comp(a_p, p) ⇒ a(p^k) = χ_k(a_p, p)
    ell_p2, ell_p3  a(p²) = a_p² − p, a(p³) = a_p³ − 2pa_p
    ell_rec         a(p^{k+2}) = a_p·a(p^{k+1}) − p·a(p^k)
    ell_bad         bad prime (1×1, ε_p): a(p^k) = ε_p^k
  Lean 4 core only, no axioms.
-/
import lib.WeierTwoCount

namespace LibEllL
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

def comp (a d : R) : Nat → Nat → R := fun i j =>
  cond (Nat.beq i 0) (cond (Nat.beq j 0) a (K.neg d)) (cond (Nat.beq j 0) K.one K.zero)

theorem comp_tr (a d : R) : LibMat.trace (LibSum.toSemi K) 2 (comp K a d) = a := by
  show K.add a (K.add K.zero K.zero) = a; lib_ring

theorem comp_det (a d : R) : LibDet.det K 2 (comp K a d) = d := by
  rw [LibDet.det_two]; show K.add (K.mul a K.zero) (K.neg (K.mul (K.neg d) K.one)) = d; lib_ring

theorem chi2 (a d : R) : LibSU2Char.chi K a d 2 = K.add (K.mul a a) (K.neg d) := by
  show K.add (K.mul a (K.add (K.mul a K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one)) = _; lib_ring

theorem chi3 (a d : R) : LibSU2Char.chi K a d 3
    = K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.add K.one K.one) (K.mul a d))) := by
  rw [LibSU2Char.chi_rec, chi2]
  show K.add (K.mul a _) (K.neg (K.mul d (K.add (K.mul a K.one) (K.neg (K.mul d K.zero))))) = _; lib_ring

variable (a d : R) (f : Nat → R) (p : Nat)
  (hfl : ∀ j N, j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N 2 (comp K a d))) j)

include hfl in
/-- **Good prime: a(p^k) = χ_k(a_p, p).** -/
theorem ell_pp (k : Nat) : f (p ^ k) = LibSU2Char.chi K a d k := by
  rw [LibDirGL2.gl2_pp K _ f p hfl k, comp_tr, comp_det]

include hfl in
theorem ell_p2 : f (p ^ 2) = K.add (K.mul a a) (K.neg d) := by rw [ell_pp K a d f p hfl 2, chi2]

include hfl in
theorem ell_p3 : f (p ^ 3) = K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.add K.one K.one) (K.mul a d))) := by
  rw [ell_pp K a d f p hfl 3, chi3]

include hfl in
/-- **a(p^{k+2}) = a_p a(p^{k+1}) − p a(p^k).** -/
theorem ell_rec (k : Nat) : f (p ^ (k + 2)) = K.add (K.mul a (f (p ^ (k + 1)))) (K.neg (K.mul d (f (p ^ k)))) := by
  rw [ell_pp K a d f p hfl, ell_pp K a d f p hfl, ell_pp K a d f p hfl]; exact LibSU2Char.chi_rec K a d k

/-- **Bad prime: a(p^k) = ε^k.** -/
theorem ell_bad (ε : R) (g : Nat → R) (q : Nat)
    (hgl : ∀ j N, j ≤ N → g (q ^ j) = coeff K N (tinv K N (Dm K N 1 (fun _ _ => ε))) j) (k : Nat) :
    g (q ^ k) = pw K ε k := LibDirGL2.gl1_pp K ε g q hgl k

end LibEllL

#print axioms LibEllL.ell_pp
#print axioms LibEllL.ell_p3
#print axioms LibEllL.ell_rec
#print axioms LibEllL.ell_bad

#print axioms LibEllL.comp_tr
#print axioms LibEllL.comp_det
#print axioms LibEllL.chi2
#print axioms LibEllL.chi3
#print axioms LibEllL.ell_p2
