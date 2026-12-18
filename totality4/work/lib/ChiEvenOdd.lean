/-
  lib/ChiEvenOdd.lean — T46 shared library: even and odd subsequences of SU(2)/GL2 characters chi_n(t, d).
    chi_step2     chi_(m+4) = (t^2 − 2d) chi_(m+2) − d^2 chi_m
    rec2_sum      w_(n+2) = c1 w_(n+1) − c2 w_n, Q(X) = 1 − c1 X + c2 X^2:
                  Q(X) Σ_(k<n+2) w_k X^k = w_0 + (w_1 − c1 w_0) X − w_(n+2) X^(n+2) + c2 w_(n+1) X^(n+3)
    even_sum      Q2(X) Σ_(k<n+2) chi_(2k) X^k = 1 + d X − (tail),   Q2 = 1 − (t^2 − 2d) X + d^2 X^2
    odd_sum       Q2(X) Σ_(k<n+2) chi_(2k+1) X^k = t − (tail)
    q2_split      t = a + b, d = a b  ⇒  Q2(X) = (1 − a^2 X)(1 − b^2 X)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RSChiSq

namespace LibChiEvenOdd
open DetChain YMChain LibORingGeo LibRing LibRSChiSq

section
variable {R : Type} (K : DetChain.CRing R)

/-- t^2 − 2d. -/
def v (t d : R) : R := K.add (K.mul t t) (K.neg (K.add d d))

theorem chi_step2 (t d : R) (m : Nat) :
    LibSU2Char.chi K t d (m + 4)
      = K.add (K.mul (v K t d) (LibSU2Char.chi K t d (m + 2))) (K.neg (K.mul (K.mul d d) (LibSU2Char.chi K t d m))) := by
  rw [show m + 4 = (m + 2) + 2 from rfl, LibSU2Char.chi_rec, show m + 2 + 1 = (m + 1) + 2 from rfl, LibSU2Char.chi_rec,
    LibSU2Char.chi_rec]
  unfold v
  generalize LibSU2Char.chi K t d (m + 1) = a; generalize LibSU2Char.chi K t d m = b
  lib_ring

/-- 1 − c1 X + c2 X^2. -/
def Q2 (c1 c2 X : R) : R := K.add (K.add K.one (K.neg (K.mul c1 X))) (K.mul c2 (K.mul X X))

theorem rec2_sum (c1 c2 X : R) (w : Nat → R)
    (hw : ∀ n, w (n + 2) = K.add (K.mul c1 (w (n + 1))) (K.neg (K.mul c2 (w n)))) :
    ∀ n, K.mul (Q2 K c1 c2 X) (sN K (ws K w X) (n + 2))
      = K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) X))
          (K.neg (K.mul (w (n + 2)) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul c2 (w (n + 1))) (LibRing.pw K X (n + 3)))
  | 0 => by
    rw [hw 0]
    show K.mul (Q2 K c1 c2 X) (K.add (K.add K.zero (K.mul (w 0) K.one)) (K.mul (w 1) (K.mul K.one X)))
      = K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) X))
          (K.neg (K.mul (K.add (K.mul c1 (w 1)) (K.neg (K.mul c2 (w 0)))) (K.mul (K.mul K.one X) X))))
        (K.mul (K.mul c2 (w 1)) (K.mul (K.mul (K.mul K.one X) X) X))
    unfold Q2; lib_ring
  | n + 1 => by
    show K.mul (Q2 K c1 c2 X) (K.add (sN K (ws K w X) (n + 2)) (ws K w X (n + 2))) = _
    rw [show K.mul (Q2 K c1 c2 X) (K.add (sN K (ws K w X) (n + 2)) (ws K w X (n + 2)))
      = K.add (K.mul (Q2 K c1 c2 X) (sN K (ws K w X) (n + 2))) (K.mul (Q2 K c1 c2 X) (ws K w X (n + 2))) from by lib_ring,
      rec2_sum c1 c2 X w hw n, hw (n + 1)]
    show K.add (K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) X))
          (K.neg (K.mul (w (n + 2)) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul c2 (w (n + 1))) (K.mul (LibRing.pw K X (n + 2)) X)))
      (K.mul (Q2 K c1 c2 X) (K.mul (w (n + 2)) (LibRing.pw K X (n + 2))))
      = K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) X))
          (K.neg (K.mul (K.add (K.mul c1 (w (n + 2))) (K.neg (K.mul c2 (w (n + 1))))) (K.mul (LibRing.pw K X (n + 2)) X))))
        (K.mul (K.mul c2 (w (n + 2))) (K.mul (K.mul (LibRing.pw K X (n + 2)) X) X))
    unfold Q2
    generalize w (n + 2) = a2; generalize w (n + 1) = a1; generalize LibRing.pw K X (n + 2) = P
    lib_ring

theorem chi1 (t d : R) : LibSU2Char.chi K t d 1 = t := by
  show K.add (K.mul t K.one) (K.neg (K.mul d K.zero)) = t; lib_ring

theorem chi2' (t d : R) : LibSU2Char.chi K t d 2 = K.add (K.mul t t) (K.neg d) := by
  rw [LibSU2Char.chi_rec, chi1]; show K.add (K.mul t t) (K.neg (K.mul d K.one)) = _; lib_ring

theorem chi3' (t d : R) : LibSU2Char.chi K t d 3 = K.add (K.mul t (K.mul t t)) (K.neg (K.mul (K.add d d) t)) := by
  rw [show (3 : Nat) = 1 + 2 from rfl, LibSU2Char.chi_rec, chi2', chi1]; lib_ring

/-- **Even characters: the Sym^2 series.** -/
theorem even_sum (t d X : R) (n : Nat) :
    K.mul (Q2 K (v K t d) (K.mul d d) X) (sN K (ws K (fun k => LibSU2Char.chi K t d (2 * k)) X) (n + 2))
      = K.add (K.add (K.add K.one (K.mul d X)) (K.neg (K.mul (LibSU2Char.chi K t d (2 * (n + 2))) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (K.mul d d) (LibSU2Char.chi K t d (2 * (n + 1)))) (LibRing.pw K X (n + 3))) := by
  rw [rec2_sum K _ _ X (fun k => LibSU2Char.chi K t d (2 * k))
    (fun m => by
      show LibSU2Char.chi K t d (2 * m + 4) = _
      rw [chi_step2]; rfl) n]
  show K.add (K.add (K.add K.one (K.mul (K.add (LibSU2Char.chi K t d 2) (K.neg (K.mul (v K t d) K.one))) X)) _) _ = _
  rw [chi2']; unfold v
  generalize LibSU2Char.chi K t d (2 * (n + 2)) = a; generalize LibSU2Char.chi K t d (2 * (n + 1)) = b
  lib_ring

/-- **Odd characters.** -/
theorem odd_sum (t d X : R) (n : Nat) :
    K.mul (Q2 K (v K t d) (K.mul d d) X) (sN K (ws K (fun k => LibSU2Char.chi K t d (2 * k + 1)) X) (n + 2))
      = K.add (K.add t (K.neg (K.mul (LibSU2Char.chi K t d (2 * (n + 2) + 1)) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (K.mul d d) (LibSU2Char.chi K t d (2 * (n + 1) + 1))) (LibRing.pw K X (n + 3))) := by
  rw [rec2_sum K _ _ X (fun k => LibSU2Char.chi K t d (2 * k + 1))
    (fun m => by
      show LibSU2Char.chi K t d ((2 * m + 1) + 4) = _
      rw [chi_step2]; rfl) n]
  show K.add (K.add (K.add (LibSU2Char.chi K t d 1) (K.mul (K.add (LibSU2Char.chi K t d 3) (K.neg (K.mul (v K t d) (LibSU2Char.chi K t d 1)))) X)) _) _ = _
  rw [chi3', chi1]; unfold v
  generalize LibSU2Char.chi K t d (2 * (n + 2) + 1) = a; generalize LibSU2Char.chi K t d (2 * (n + 1) + 1) = b
  lib_ring

theorem q2_split (a b X : R) :
    Q2 K (v K (K.add a b) (K.mul a b)) (K.mul (K.mul a b) (K.mul a b)) X
      = K.mul (K.add K.one (K.neg (K.mul (K.mul a a) X))) (K.add K.one (K.neg (K.mul (K.mul b b) X))) := by
  unfold Q2 v; lib_ring
end

end LibChiEvenOdd

#print axioms LibChiEvenOdd.chi_step2
#print axioms LibChiEvenOdd.rec2_sum
#print axioms LibChiEvenOdd.chi1
#print axioms LibChiEvenOdd.chi2'
#print axioms LibChiEvenOdd.chi3'
#print axioms LibChiEvenOdd.even_sum
#print axioms LibChiEvenOdd.odd_sum
#print axioms LibChiEvenOdd.q2_split
