/-
  lib/RSChiSq.lean — T46 shared library: the Rankin–Selberg series Σ chi_n(t, d)^2 s^n of SU(2)/GL2 characters.
    rs_rec        chi_(n+3)^2 = (t^2 − d) chi_(n+2)^2 − d (t^2 − d) chi_(n+1)^2 + d^3 chi_n^2
    Q3, rec3_sum  for w_(n+3) = c1 w_(n+2) − c2 w_(n+1) + c3 w_n and Q(s) = 1 − c1 s + c2 s^2 − c3 s^3:
                  Q(s) Σ_(k<n+3) w_k s^k = H(s) − w_(n+3) s^(n+3) + (c2 w_(n+2) − c3 w_(n+1)) s^(n+4) − c3 w_(n+2) s^(n+5)
    rs_euler      Q3(s) Σ_(k<n+3) chi_k^2 s^k = 1 + d s − (tail), Q3 = 1 − (t^2 − d) s + d (t^2 − d) s^2 − d^3 s^3
    rs_split      t = a + b, d = a b  ⇒  Q3(s) = (1 − a^2 s)(1 − a b s)(1 − b^2 s) = (1 − d s)(1 − (t^2 − 2d) s + d^2 s^2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiEuler

namespace LibRSChiSq
open DetChain YMChain LibORingGeo LibRing

section
variable {R : Type} (K : DetChain.CRing R)

/-- chi_n^2. -/
def w2 (t d : R) (n : Nat) : R := K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n)

/-- t^2 − d. -/
def u (t d : R) : R := K.add (K.mul t t) (K.neg d)

theorem rs_rec (t d : R) (n : Nat) :
    w2 K t d (n + 3) = K.add (K.add (K.mul (u K t d) (w2 K t d (n + 2))) (K.neg (K.mul (K.mul d (u K t d)) (w2 K t d (n + 1)))))
      (K.mul (K.mul d (K.mul d d)) (w2 K t d n)) := by
  unfold w2 u
  rw [show (n + 3) = (n + 1) + 2 from rfl, LibSU2Char.chi_rec, LibSU2Char.chi_rec]
  generalize LibSU2Char.chi K t d (n + 1) = a; generalize LibSU2Char.chi K t d n = b
  lib_ring

/-- 1 − c1 s + c2 s^2 − c3 s^3. -/
def Q3 (c1 c2 c3 s : R) : R :=
  K.add (K.add (K.add K.one (K.neg (K.mul c1 s))) (K.mul c2 (K.mul s s))) (K.neg (K.mul c3 (K.mul s (K.mul s s))))


def ws (w : Nat → R) (s : R) (k : Nat) : R := K.mul (w k) (LibRing.pw K s k)

theorem rec3_sum (c1 c2 c3 s : R) (w : Nat → R)
    (hw : ∀ n, w (n + 3) = K.add (K.add (K.mul c1 (w (n + 2))) (K.neg (K.mul c2 (w (n + 1))))) (K.mul c3 (w n))) :
    ∀ n, K.mul (Q3 K c1 c2 c3 s) (sN K (ws K w s) (n + 3))
      = K.add (K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) s))
            (K.mul (K.add (K.add (w 2) (K.neg (K.mul c1 (w 1)))) (K.mul c2 (w 0))) (K.mul s s)))
          (K.neg (K.mul (w (n + 3)) (LibRing.pw K s (n + 3)))))
        (K.add (K.mul (K.add (K.mul c2 (w (n + 2))) (K.neg (K.mul c3 (w (n + 1))))) (LibRing.pw K s (n + 4)))
          (K.neg (K.mul (K.mul c3 (w (n + 2))) (LibRing.pw K s (n + 5)))))
  | 0 => by
    rw [hw 0]
    show K.mul (Q3 K c1 c2 c3 s) (K.add (K.add (K.add K.zero (K.mul (w 0) K.one)) (K.mul (w 1) (K.mul K.one s)))
        (K.mul (w 2) (K.mul (K.mul K.one s) s))) = K.add (K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) s))
            (K.mul (K.add (K.add (w 2) (K.neg (K.mul c1 (w 1)))) (K.mul c2 (w 0))) (K.mul s s)))
          (K.neg (K.mul (K.add (K.add (K.mul c1 (w 2)) (K.neg (K.mul c2 (w 1)))) (K.mul c3 (w 0))) (K.mul (K.mul (K.mul K.one s) s) s))))
        (K.add (K.mul (K.add (K.mul c2 (w 2)) (K.neg (K.mul c3 (w 1)))) (K.mul (K.mul (K.mul (K.mul K.one s) s) s) s))
          (K.neg (K.mul (K.mul c3 (w 2)) (K.mul (K.mul (K.mul (K.mul (K.mul K.one s) s) s) s) s))))
    unfold Q3; lib_ring
  | n + 1 => by
    show K.mul (Q3 K c1 c2 c3 s) (K.add (sN K (ws K w s) (n + 3)) (ws K w s (n + 3))) = _
    rw [show K.mul (Q3 K c1 c2 c3 s) (K.add (sN K (ws K w s) (n + 3)) (ws K w s (n + 3)))
      = K.add (K.mul (Q3 K c1 c2 c3 s) (sN K (ws K w s) (n + 3))) (K.mul (Q3 K c1 c2 c3 s) (ws K w s (n + 3))) from by lib_ring,
      rec3_sum c1 c2 c3 s w hw n, hw (n + 1)]
    show K.add (K.add (K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) s))
            (K.mul (K.add (K.add (w 2) (K.neg (K.mul c1 (w 1)))) (K.mul c2 (w 0))) (K.mul s s)))
          (K.neg (K.mul (w (n + 3)) (LibRing.pw K s (n + 3)))))
        (K.add (K.mul (K.add (K.mul c2 (w (n + 2))) (K.neg (K.mul c3 (w (n + 1))))) (K.mul (LibRing.pw K s (n + 3)) s))
          (K.neg (K.mul (K.mul c3 (w (n + 2))) (K.mul (K.mul (LibRing.pw K s (n + 3)) s) s)))))
      (K.mul (Q3 K c1 c2 c3 s) (K.mul (w (n + 3)) (LibRing.pw K s (n + 3))))
      = K.add (K.add (K.add (K.add (w 0) (K.mul (K.add (w 1) (K.neg (K.mul c1 (w 0)))) s))
            (K.mul (K.add (K.add (w 2) (K.neg (K.mul c1 (w 1)))) (K.mul c2 (w 0))) (K.mul s s)))
          (K.neg (K.mul (K.add (K.add (K.mul c1 (w (n + 3))) (K.neg (K.mul c2 (w (n + 2))))) (K.mul c3 (w (n + 1))))
            (K.mul (LibRing.pw K s (n + 3)) s))))
        (K.add (K.mul (K.add (K.mul c2 (w (n + 3))) (K.neg (K.mul c3 (w (n + 2))))) (K.mul (K.mul (LibRing.pw K s (n + 3)) s) s))
          (K.neg (K.mul (K.mul c3 (w (n + 3))) (K.mul (K.mul (K.mul (LibRing.pw K s (n + 3)) s) s) s))))
    unfold Q3
    generalize w (n + 3) = a3; generalize w (n + 2) = a2; generalize w (n + 1) = a1
    generalize LibRing.pw K s (n + 3) = P
    lib_ring

/-- **The Rankin–Selberg series of SU(2)/GL2 characters.** -/
theorem rs_euler (t d s : R) (n : Nat) :
    K.mul (Q3 K (u K t d) (K.mul d (u K t d)) (K.mul d (K.mul d d)) s) (sN K (ws K (w2 K t d) s) (n + 3))
      = K.add (K.add (K.add K.one (K.mul d s)) (K.neg (K.mul (w2 K t d (n + 3)) (LibRing.pw K s (n + 3)))))
        (K.add (K.mul (K.add (K.mul (K.mul d (u K t d)) (w2 K t d (n + 2))) (K.neg (K.mul (K.mul d (K.mul d d)) (w2 K t d (n + 1))))) (LibRing.pw K s (n + 4)))
          (K.neg (K.mul (K.mul (K.mul d (K.mul d d)) (w2 K t d (n + 2))) (LibRing.pw K s (n + 5))))) := by
  rw [rec3_sum K _ _ _ s (w2 K t d) (rs_rec K t d) n]
  have h0 : w2 K t d 0 = K.one := by show K.mul K.one K.one = K.one; lib_ring
  have h1 : w2 K t d 1 = K.mul t t := by
    show K.mul (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) = K.mul t t; lib_ring
  have h2 : w2 K t d 2 = K.mul (u K t d) (u K t d) := by
    unfold w2 u; rw [LibSU2Char.chi_rec]
    show K.mul (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one)))
      (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))) = _
    lib_ring
  rw [h0, h1, h2]
  unfold u
  generalize w2 K t d (n + 3) = a3; generalize w2 K t d (n + 2) = a2; generalize w2 K t d (n + 1) = a1
  lib_ring

theorem rs_split (a b s : R) :
    Q3 K (u K (K.add a b) (K.mul a b)) (K.mul (K.mul a b) (u K (K.add a b) (K.mul a b)))
        (K.mul (K.mul a b) (K.mul (K.mul a b) (K.mul a b))) s
      = K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul a a) s))) (K.add K.one (K.neg (K.mul (K.mul a b) s))))
          (K.add K.one (K.neg (K.mul (K.mul b b) s))) := by
  unfold Q3 u; lib_ring

theorem rs_split2 (t d s : R) :
    Q3 K (u K t d) (K.mul d (u K t d)) (K.mul d (K.mul d d)) s
      = K.mul (K.add K.one (K.neg (K.mul d s)))
          (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul t t) (K.neg (K.add d d))) s))) (K.mul (K.mul d d) (K.mul s s))) := by
  unfold Q3 u; lib_ring

theorem rs_su2 (t s : R) :
    Q3 K (u K t K.one) (K.mul K.one (u K t K.one)) (K.mul K.one (K.mul K.one K.one)) s
      = K.mul (K.add K.one (K.neg s))
          (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul t t) (K.neg (K.add K.one K.one))) s))) (K.mul s s)) := by
  unfold Q3 u; lib_ring
end

end LibRSChiSq

#print axioms LibRSChiSq.rs_rec
#print axioms LibRSChiSq.rec3_sum
#print axioms LibRSChiSq.rs_euler
#print axioms LibRSChiSq.rs_split
#print axioms LibRSChiSq.rs_split2
#print axioms LibRSChiSq.rs_su2
