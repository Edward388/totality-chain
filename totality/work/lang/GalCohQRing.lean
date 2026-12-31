/-
  lang/GalCohQRing — LGL Shimura step E4 (R(√d) is a commutative ring). For the product qmul of lang/GalCohH90Q and
  the sum qadd of lang/GalCohQAdd on pairs (u, v) = u + v√d:
      a b = b a,   (a b) c = a (b c),   a (b + c) = a b + a c,   1 a = a,   √d · √d = d             (qmul_comm, qmul_assoc, qmul_add, qone_mul, sqrt_sq)
  so the quadratic extension used in lang/GalCohH90Q, lang/GalCohQNorm, lang/GalCohQCob, lang/GalCohQTr is a
  commutative ring in which √d = (0, 1) squares to d.
    qmul_comm, qmul_assoc, qmul_add, qone_mul, sqrt_sq
  Lean 4 core plus lang/GalCohQAdd; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohQAdd

namespace GalCohQRing

open DetChain LibRing GalCohH90Q GalCohQAdd

section
variable {R : Type} (K : CRing R)

theorem qmul_comm (d u v p w : R) : qmul K d (u, v) (p, w) = qmul K d (p, w) (u, v) := by
  have h1 : K.add (K.mul u p) (K.mul d (K.mul v w)) = K.add (K.mul p u) (K.mul d (K.mul w v)) := by lib_ring
  have h2 : K.add (K.mul u w) (K.mul v p) = K.add (K.mul p v) (K.mul w u) := by lib_ring
  show (K.add (K.mul u p) (K.mul d (K.mul v w)), K.add (K.mul u w) (K.mul v p))
    = (K.add (K.mul p u) (K.mul d (K.mul w v)), K.add (K.mul p v) (K.mul w u))
  rw [h1, h2]

theorem qmul_assoc (d u v p w s t : R) :
    qmul K d (qmul K d (u, v) (p, w)) (s, t) = qmul K d (u, v) (qmul K d (p, w) (s, t)) := by
  have h1 : K.add (K.mul (K.add (K.mul u p) (K.mul d (K.mul v w))) s) (K.mul d (K.mul (K.add (K.mul u w) (K.mul v p)) t))
      = K.add (K.mul u (K.add (K.mul p s) (K.mul d (K.mul w t)))) (K.mul d (K.mul v (K.add (K.mul p t) (K.mul w s)))) := by
    lib_ring
  have h2 : K.add (K.mul (K.add (K.mul u p) (K.mul d (K.mul v w))) t) (K.mul (K.add (K.mul u w) (K.mul v p)) s)
      = K.add (K.mul u (K.add (K.mul p t) (K.mul w s))) (K.mul v (K.add (K.mul p s) (K.mul d (K.mul w t)))) := by
    lib_ring
  show (K.add (K.mul (K.add (K.mul u p) (K.mul d (K.mul v w))) s) (K.mul d (K.mul (K.add (K.mul u w) (K.mul v p)) t)),
      K.add (K.mul (K.add (K.mul u p) (K.mul d (K.mul v w))) t) (K.mul (K.add (K.mul u w) (K.mul v p)) s))
    = (K.add (K.mul u (K.add (K.mul p s) (K.mul d (K.mul w t)))) (K.mul d (K.mul v (K.add (K.mul p t) (K.mul w s)))),
      K.add (K.mul u (K.add (K.mul p t) (K.mul w s))) (K.mul v (K.add (K.mul p s) (K.mul d (K.mul w t)))))
  rw [h1, h2]

theorem qmul_add (d u v p w s t : R) :
    qmul K d (u, v) (qadd K (p, w) (s, t)) = qadd K (qmul K d (u, v) (p, w)) (qmul K d (u, v) (s, t)) := by
  have h1 : K.add (K.mul u (K.add p s)) (K.mul d (K.mul v (K.add w t)))
      = K.add (K.add (K.mul u p) (K.mul d (K.mul v w))) (K.add (K.mul u s) (K.mul d (K.mul v t))) := by lib_ring
  have h2 : K.add (K.mul u (K.add w t)) (K.mul v (K.add p s))
      = K.add (K.add (K.mul u w) (K.mul v p)) (K.add (K.mul u t) (K.mul v s)) := by lib_ring
  show (K.add (K.mul u (K.add p s)) (K.mul d (K.mul v (K.add w t))), K.add (K.mul u (K.add w t)) (K.mul v (K.add p s)))
    = (K.add (K.add (K.mul u p) (K.mul d (K.mul v w))) (K.add (K.mul u s) (K.mul d (K.mul v t))),
      K.add (K.add (K.mul u w) (K.mul v p)) (K.add (K.mul u t) (K.mul v s)))
  rw [h1, h2]

theorem qone_mul (d u v : R) : qmul K d (K.one, K.zero) (u, v) = (u, v) := by
  have h1 : K.add (K.mul K.one u) (K.mul d (K.mul K.zero v)) = u := by lib_ring
  have h2 : K.add (K.mul K.one v) (K.mul K.zero u) = v := by lib_ring
  show (K.add (K.mul K.one u) (K.mul d (K.mul K.zero v)), K.add (K.mul K.one v) (K.mul K.zero u)) = (u, v)
  rw [h1, h2]

/-- **√d · √d = d.** -/
theorem sqrt_sq (d : R) : qmul K d (K.zero, K.one) (K.zero, K.one) = (d, K.zero) := by
  have h1 : K.add (K.mul K.zero K.zero) (K.mul d (K.mul K.one K.one)) = d := by lib_ring
  have h2 : K.add (K.mul K.zero K.one) (K.mul K.one K.zero) = (K.zero : R) := by lib_ring
  show (K.add (K.mul K.zero K.zero) (K.mul d (K.mul K.one K.one)), K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = (d, K.zero)
  rw [h1, h2]

end

end GalCohQRing

#print axioms GalCohQRing.qmul_comm
#print axioms GalCohQRing.qmul_assoc
#print axioms GalCohQRing.qmul_add
#print axioms GalCohQRing.qone_mul
#print axioms GalCohQRing.sqrt_sq
