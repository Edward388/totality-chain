/-
  lib/ChiMod3.lean — T46 shared library: SU(2)/GL2 characters chi_n(t, d) along residue classes mod 3 (Sym^3 form).
    chi_step3     chi_(m+6) = (t^3 − 3td) chi_(m+3) − d^3 chi_m
    sum30         Q(X) Σ_(k<n+2) chi_(3k) X^k   = 1 + d t X − (tail),  Q = 1 − (t^3 − 3td) X + d^3 X^2
    sum31         Q(X) Σ_(k<n+2) chi_(3k+1) X^k = t + d^2 X − (tail)
    sum32         Q(X) Σ_(k<n+2) chi_(3k+2) X^k = t^2 − d − (tail)
    q3_split      t = a + b, d = a b  ⇒  Q(X) = (1 − a^3 X)(1 − b^3 X)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiEvenOdd

namespace LibChiMod3
open DetChain YMChain LibORingGeo LibRing LibRSChiSq LibChiEvenOdd

section
variable {R : Type} (K : DetChain.CRing R)

/-- t^3 − 3td. -/
def p3 (t d : R) : R := K.add (K.mul t (K.mul t t)) (K.neg (K.mul (K.add d (K.add d d)) t))

theorem chi_step3 (t d : R) (m : Nat) :
    LibSU2Char.chi K t d (m + 6)
      = K.add (K.mul (p3 K t d) (LibSU2Char.chi K t d (m + 3))) (K.neg (K.mul (K.mul d (K.mul d d)) (LibSU2Char.chi K t d m))) := by
  rw [show m + 6 = (m + 4) + 2 from rfl, LibSU2Char.chi_rec, show m + 4 + 1 = (m + 3) + 2 from rfl, LibSU2Char.chi_rec,
    show m + 4 = (m + 2) + 2 from rfl, LibSU2Char.chi_rec, show m + 3 = (m + 1) + 2 from rfl, LibSU2Char.chi_rec,
    LibSU2Char.chi_rec]
  unfold p3
  generalize LibSU2Char.chi K t d (m + 1) = a; generalize LibSU2Char.chi K t d m = b
  lib_ring

theorem chi4' (t d : R) : LibSU2Char.chi K t d 4
    = K.add (K.add (K.mul (K.mul t t) (K.mul t t)) (K.neg (K.mul (K.add d (K.add d d)) (K.mul t t)))) (K.mul d d) := by
  rw [show (4 : Nat) = 2 + 2 from rfl, LibSU2Char.chi_rec, show (2 + 1 : Nat) = 3 from rfl, chi3', chi2']; lib_ring

theorem chi5' (t d : R) : LibSU2Char.chi K t d 5
    = K.add (K.add (K.mul t (K.mul (K.mul t t) (K.mul t t))) (K.neg (K.mul (K.add (K.add d d) (K.add d d)) (K.mul t (K.mul t t)))))
        (K.mul (K.add d (K.add d d)) (K.mul t d)) := by
  rw [show (5 : Nat) = 3 + 2 from rfl, LibSU2Char.chi_rec, show (3 + 1 : Nat) = 4 from rfl, chi4', chi3']; lib_ring

theorem sum30 (t d X : R) (n : Nat) :
    K.mul (Q2 K (p3 K t d) (K.mul d (K.mul d d)) X) (sN K (ws K (fun k => LibSU2Char.chi K t d (3 * k)) X) (n + 2))
      = K.add (K.add (K.add K.one (K.mul (K.mul d t) X)) (K.neg (K.mul (LibSU2Char.chi K t d (3 * (n + 2))) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (K.mul d (K.mul d d)) (LibSU2Char.chi K t d (3 * (n + 1)))) (LibRing.pw K X (n + 3))) := by
  rw [rec2_sum K _ _ X (fun k => LibSU2Char.chi K t d (3 * k))
    (fun m => by show LibSU2Char.chi K t d (3 * m + 6) = _; rw [chi_step3]; rfl) n]
  show K.add (K.add (K.add K.one (K.mul (K.add (LibSU2Char.chi K t d 3) (K.neg (K.mul (p3 K t d) K.one))) X)) _) _ = _
  rw [chi3']; unfold p3
  generalize LibSU2Char.chi K t d (3 * (n + 2)) = a; generalize LibSU2Char.chi K t d (3 * (n + 1)) = b
  lib_ring

theorem sum31 (t d X : R) (n : Nat) :
    K.mul (Q2 K (p3 K t d) (K.mul d (K.mul d d)) X) (sN K (ws K (fun k => LibSU2Char.chi K t d (3 * k + 1)) X) (n + 2))
      = K.add (K.add (K.add t (K.mul (K.mul d d) X)) (K.neg (K.mul (LibSU2Char.chi K t d (3 * (n + 2) + 1)) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (K.mul d (K.mul d d)) (LibSU2Char.chi K t d (3 * (n + 1) + 1))) (LibRing.pw K X (n + 3))) := by
  rw [rec2_sum K _ _ X (fun k => LibSU2Char.chi K t d (3 * k + 1))
    (fun m => by show LibSU2Char.chi K t d ((3 * m + 1) + 6) = _; rw [chi_step3]; rfl) n]
  show K.add (K.add (K.add (LibSU2Char.chi K t d 1) (K.mul (K.add (LibSU2Char.chi K t d 4) (K.neg (K.mul (p3 K t d) (LibSU2Char.chi K t d 1)))) X)) _) _ = _
  rw [chi4', chi1]; unfold p3
  generalize LibSU2Char.chi K t d (3 * (n + 2) + 1) = a; generalize LibSU2Char.chi K t d (3 * (n + 1) + 1) = b
  lib_ring

theorem sum32 (t d X : R) (n : Nat) :
    K.mul (Q2 K (p3 K t d) (K.mul d (K.mul d d)) X) (sN K (ws K (fun k => LibSU2Char.chi K t d (3 * k + 2)) X) (n + 2))
      = K.add (K.add (K.add (K.mul t t) (K.neg d)) (K.neg (K.mul (LibSU2Char.chi K t d (3 * (n + 2) + 2)) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (K.mul d (K.mul d d)) (LibSU2Char.chi K t d (3 * (n + 1) + 2))) (LibRing.pw K X (n + 3))) := by
  rw [rec2_sum K _ _ X (fun k => LibSU2Char.chi K t d (3 * k + 2))
    (fun m => by show LibSU2Char.chi K t d ((3 * m + 2) + 6) = _; rw [chi_step3]; rfl) n]
  show K.add (K.add (K.add (LibSU2Char.chi K t d 2) (K.mul (K.add (LibSU2Char.chi K t d 5) (K.neg (K.mul (p3 K t d) (LibSU2Char.chi K t d 2)))) X)) _) _ = _
  rw [chi5', chi2']; unfold p3
  generalize LibSU2Char.chi K t d (3 * (n + 2) + 2) = a; generalize LibSU2Char.chi K t d (3 * (n + 1) + 2) = b
  lib_ring

theorem q3_split (a b X : R) :
    Q2 K (p3 K (K.add a b) (K.mul a b)) (K.mul (K.mul a b) (K.mul (K.mul a b) (K.mul a b))) X
      = K.mul (K.add K.one (K.neg (K.mul (K.mul a (K.mul a a)) X))) (K.add K.one (K.neg (K.mul (K.mul b (K.mul b b)) X))) := by
  unfold Q2 p3; lib_ring
end

end LibChiMod3

#print axioms LibChiMod3.chi_step3
#print axioms LibChiMod3.chi4'
#print axioms LibChiMod3.chi5'
#print axioms LibChiMod3.sum30
#print axioms LibChiMod3.sum31
#print axioms LibChiMod3.sum32
#print axioms LibChiMod3.q3_split
