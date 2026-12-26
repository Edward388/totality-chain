/-
  lang/ZetaTwo — LGL Shimura step, piece E9 (the zeta function of a genus one curve is fixed by N_1 and N_2).
  With N_n = 1 + q^n − s_n(a, q) (lang/FrobTrace2), N_1 = 1 + q − a and N_2 = 1 + q^2 − (a^2 − 2q), so
      N_2 + N_1^2 = 2 (1 + q) N_1                                                    (two_rel)
  Hence if 2 N_1 is cancellable, (a, q) and therefore every N_n are determined by N_1 and N_2:
      N_1 = N'_1, N_2 = N'_2  ⇒  q = q', a = a'  ⇒  N_n = N'_n for all n    (q_det, a_det, count_det)
  (q = (N_2 + N_1^2)/(2 N_1) − 1 over F_q-counts, the classical fact that Z(T) needs only #E(F_q) and #E(F_(q^2))).
    two_rel, q_det, a_det, count_det
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace ZetaTwo

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- **N_2 + N_1^2 = 2 (1 + q) N_1.** -/
theorem two_rel (a q : R) :
    K.add (K.add (K.add K.one (powR K q 2)) (K.neg (sN K a q 2)))
      (K.mul (K.add (K.add K.one q) (K.neg a)) (K.add (K.add K.one q) (K.neg a)))
    = K.mul (K.mul (K.add K.one K.one) (K.add K.one q)) (K.add (K.add K.one q) (K.neg a)) := by
  show K.add (K.add (K.add K.one (K.mul q (K.mul q K.one)))
      (K.neg (K.add (K.mul a a) (K.neg (K.mul q (K.add K.one K.one))))))
      (K.mul (K.add (K.add K.one q) (K.neg a)) (K.add (K.add K.one q) (K.neg a)))
    = K.mul (K.mul (K.add K.one K.one) (K.add K.one q)) (K.add (K.add K.one q) (K.neg a))
  lib_ring

/-- **q is determined by N_1 and N_2 when 2 N_1 is cancellable.** -/
theorem q_det (a q a' q' : R)
    (h1 : K.add (K.add K.one q) (K.neg a) = K.add (K.add K.one q') (K.neg a'))
    (h2 : K.add (K.add K.one (powR K q 2)) (K.neg (sN K a q 2)) = K.add (K.add K.one (powR K q' 2)) (K.neg (sN K a' q' 2)))
    (hc : ∀ x, K.mul (K.mul (K.add K.one K.one) (K.add (K.add K.one q) (K.neg a))) x = K.zero → x = K.zero) :
    q = q' := by
  have r := two_rel K a q
  have r' := two_rel K a' q'
  rw [h2, h1] at r
  have e : K.mul (K.mul (K.add K.one K.one) (K.add (K.add K.one q) (K.neg a))) (K.add q (K.neg q')) = K.zero := by
    have e1 : K.mul (K.mul (K.add K.one K.one) (K.add (K.add K.one q) (K.neg a))) (K.add q (K.neg q'))
        = K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one q)) (K.add (K.add K.one q') (K.neg a')))
          (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one q')) (K.add (K.add K.one q') (K.neg a')))) := by
      rw [h1]
      lib_ring
    rw [e1, ← r, ← r']
    lib_ring
  have z := hc _ e
  have e2 : q = K.add (K.add q (K.neg q')) q' := by lib_ring
  rw [e2, z]
  lib_ring

theorem a_det (a q a' q' : R) (h1 : K.add (K.add K.one q) (K.neg a) = K.add (K.add K.one q') (K.neg a')) (hq : q = q') :
    a = a' := by
  rw [hq] at h1
  have e : a = K.add (K.add (K.add K.one q') (K.neg (K.add (K.add K.one q') (K.neg a)))) K.zero := by lib_ring
  rw [e, h1]
  lib_ring

/-- **every count N_n is determined by N_1 and N_2.** -/
theorem count_det (a q a' q' : R)
    (h1 : K.add (K.add K.one q) (K.neg a) = K.add (K.add K.one q') (K.neg a'))
    (h2 : K.add (K.add K.one (powR K q 2)) (K.neg (sN K a q 2)) = K.add (K.add K.one (powR K q' 2)) (K.neg (sN K a' q' 2)))
    (hc : ∀ x, K.mul (K.mul (K.add K.one K.one) (K.add (K.add K.one q) (K.neg a))) x = K.zero → x = K.zero) (n : Nat) :
    K.add (K.add K.one (powR K q n)) (K.neg (sN K a q n)) = K.add (K.add K.one (powR K q' n)) (K.neg (sN K a' q' n)) := by
  have hq := q_det K a q a' q' h1 h2 hc
  have ha := a_det K a q a' q' h1 hq
  rw [hq, ha]

end

end ZetaTwo

#print axioms ZetaTwo.two_rel
#print axioms ZetaTwo.q_det
#print axioms ZetaTwo.a_det
#print axioms ZetaTwo.count_det
