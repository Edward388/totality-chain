/-
  lang/FrobPow4 — LGL Shimura step E9 (Lefschetz count in genus 2: the power sums of four Frobenius roots). For any four
  elements a, b, c, d of a commutative ring with elementary symmetric functions e1, …, e4 and power sums
  s_n = a^n + b^n + c^n + d^n:
      s_(n+4) = e1 s_(n+3) − e2 s_(n+2) + e3 s_(n+1) − e4 s_n                                    (ps_rec)
      s_0 = 4,  s_1 = e1,  s_2 = e1^2 − 2 e2,  s_3 = e1^3 − 3 e1 e2 + 3 e3                     (ps1, ps2, ps3)
  (each root kills its own characteristic polynomial X^4 − e1 X^3 + e2 X^2 − e3 X + e4). For a genus 2 curve over F_q,
  with N_n = q^n + 1 − s_n (Lefschetz) and e3 = q e1, e4 = q^2 (functional equation), N_1 and N_2 fix e1 and 2 e2, so
  they determine every N_n: the genus 2 analogue of lang/FrobCount1 and lang/ZetaQuartic.
    pw, pw1, pw2, pw3, pw4, e1, e2, e3, e4, ps, ps_rec, ps0, ps1, ps2, ps3
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobPow4

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- a^n. -/
def pw (a : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw a n) a

theorem pw1 (a : R) (n : Nat) : pw K a (n + 1) = K.mul (pw K a n) a := rfl

theorem pw2 (a : R) (n : Nat) : pw K a (n + 2) = K.mul (pw K a n) (K.mul a a) := by
  show K.mul (K.mul (pw K a n) a) a = K.mul (pw K a n) (K.mul a a)
  lib_ring

theorem pw3 (a : R) (n : Nat) : pw K a (n + 3) = K.mul (pw K a n) (K.mul a (K.mul a a)) := by
  show K.mul (K.mul (K.mul (pw K a n) a) a) a = K.mul (pw K a n) (K.mul a (K.mul a a))
  lib_ring

theorem pw4 (a : R) (n : Nat) : pw K a (n + 4) = K.mul (pw K a n) (K.mul (K.mul a a) (K.mul a a)) := by
  show K.mul (K.mul (K.mul (K.mul (pw K a n) a) a) a) a = K.mul (pw K a n) (K.mul (K.mul a a) (K.mul a a))
  lib_ring

def e1 (a b c d : R) : R := K.add (K.add (K.add a b) c) d

def e2 (a b c d : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)

def e3 (a b c d : R) : R :=
  K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)

def e4 (a b c d : R) : R := K.mul (K.mul (K.mul a b) c) d

/-- s_n = a^n + b^n + c^n + d^n. -/
def ps (a b c d : R) (n : Nat) : R := K.add (K.add (K.add (pw K a n) (pw K b n)) (pw K c n)) (pw K d n)

/-- **the power sums satisfy the characteristic recurrence.** -/
theorem ps_rec (a b c d : R) (n : Nat) :
    ps K a b c d (n + 4) = K.add (K.add (K.add (K.mul (e1 K a b c d) (ps K a b c d (n + 3)))
      (K.neg (K.mul (e2 K a b c d) (ps K a b c d (n + 2))))) (K.mul (e3 K a b c d) (ps K a b c d (n + 1))))
      (K.neg (K.mul (e4 K a b c d) (ps K a b c d n))) := by
  show K.add (K.add (K.add (pw K a (n + 4)) (pw K b (n + 4))) (pw K c (n + 4))) (pw K d (n + 4))
    = K.add (K.add (K.add (K.mul (e1 K a b c d)
        (K.add (K.add (K.add (pw K a (n + 3)) (pw K b (n + 3))) (pw K c (n + 3))) (pw K d (n + 3))))
      (K.neg (K.mul (e2 K a b c d)
        (K.add (K.add (K.add (pw K a (n + 2)) (pw K b (n + 2))) (pw K c (n + 2))) (pw K d (n + 2))))))
      (K.mul (e3 K a b c d) (K.add (K.add (K.add (pw K a (n + 1)) (pw K b (n + 1))) (pw K c (n + 1))) (pw K d (n + 1)))))
      (K.neg (K.mul (e4 K a b c d) (K.add (K.add (K.add (pw K a n) (pw K b n)) (pw K c n)) (pw K d n))))
  rw [pw4 K a n, pw4 K b n, pw4 K c n, pw4 K d n, pw3 K a n, pw3 K b n, pw3 K c n, pw3 K d n,
    pw2 K a n, pw2 K b n, pw2 K c n, pw2 K d n, pw1 K a n, pw1 K b n, pw1 K c n, pw1 K d n]
  show _ = K.add (K.add (K.add (K.mul (K.add (K.add (K.add a b) c) d) _)
      (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) _)))
      (K.mul (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)) _))
      (K.neg (K.mul (K.mul (K.mul (K.mul a b) c) d) _))
  lib_ring

theorem ps0 (a b c d : R) : ps K a b c d 0 = K.add (K.add (K.add K.one K.one) K.one) K.one := rfl

theorem ps1 (a b c d : R) : ps K a b c d 1 = e1 K a b c d := by
  show K.add (K.add (K.add (K.mul K.one a) (K.mul K.one b)) (K.mul K.one c)) (K.mul K.one d) = K.add (K.add (K.add a b) c) d
  lib_ring

theorem ps2 (a b c d : R) : ps K a b c d 2
    = K.add (K.mul (e1 K a b c d) (e1 K a b c d)) (K.neg (K.add (e2 K a b c d) (e2 K a b c d))) := by
  show K.add (K.add (K.add (K.mul (K.mul K.one a) a) (K.mul (K.mul K.one b) b)) (K.mul (K.mul K.one c) c))
      (K.mul (K.mul K.one d) d)
    = K.add (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add a b) c) d))
      (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d))
        (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d))))
  lib_ring

theorem ps3 (a b c d : R) : ps K a b c d 3
    = K.add (K.add (K.mul (e1 K a b c d) (K.mul (e1 K a b c d) (e1 K a b c d)))
      (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (e1 K a b c d) (e2 K a b c d)))))
      (K.mul (K.add (K.add K.one K.one) K.one) (e3 K a b c d)) := by
  show K.add (K.add (K.add (K.mul (K.mul (K.mul K.one a) a) a) (K.mul (K.mul (K.mul K.one b) b) b))
      (K.mul (K.mul (K.mul K.one c) c) c)) (K.mul (K.mul (K.mul K.one d) d) d)
    = K.add (K.add (K.mul (K.add (K.add (K.add a b) c) d) (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add a b) c) d)))
      (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add (K.add a b) c) d)
        (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d))))))
      (K.mul (K.add (K.add K.one K.one) K.one)
        (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)))
  lib_ring

end

end FrobPow4

#print axioms FrobPow4.pw
#print axioms FrobPow4.pw1
#print axioms FrobPow4.pw2
#print axioms FrobPow4.pw3
#print axioms FrobPow4.pw4
#print axioms FrobPow4.e1
#print axioms FrobPow4.e2
#print axioms FrobPow4.e3
#print axioms FrobPow4.e4
#print axioms FrobPow4.ps
#print axioms FrobPow4.ps_rec
#print axioms FrobPow4.ps0
#print axioms FrobPow4.ps1
#print axioms FrobPow4.ps2
#print axioms FrobPow4.ps3
