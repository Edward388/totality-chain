/-
  ns/DyLip.lean — T37 cycle 779 (goal G490 = G484b, pointwise part): the dyadic nonlinearity is one-sided Lipschitz
  mode by mode under coefficient bounds, over any ordered ring without zero divisors (ℚ included). With d = s − r,
  X1 = c_n(s_n + r_n), X2 = c_{n+1}s_{n+2}, X3 = c_{n+1}r_{n+1} and X_i² ≤ M²:
    2·d_{n+1}·(dyN(c,s)_n − dyN(c,r)_n) ≤ M(d_n² + d_{n+1}²) + 2M·d_{n+1}² + M(d_{n+1}² + d_{n+2}²).

  Lean 4 core plus ns/YoungM (young_m), ns/DyadicLarge (le_add'), NSChain (dyN), lib/RingTac.
    dy_diff      dyN(c,s)_n − dyN(c,r)_n = X1·d_n − X2·d_{n+1} − X3·d_{n+2}       (exact, d = s − r)
    dy_lip_pt    the inequality above
-/
import ns.YoungM

namespace DyLip
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge YoungM

section Gen
variable {R : Type} (K : CRing R)

theorem dy_diff (c s r : Nat → R) (n : Nat) :
    K.add (dyN K c s n) (K.neg (dyN K c r n))
      = K.add (K.add (K.mul (K.mul (c n) (K.add (s n) (r n))) (K.add (s n) (K.neg (r n))))
          (K.neg (K.mul (K.mul (c (n + 1)) (s (n + 2))) (K.add (s (n + 1)) (K.neg (r (n + 1)))))))
        (K.neg (K.mul (K.mul (c (n + 1)) (r (n + 1))) (K.add (s (n + 2)) (K.neg (r (n + 2)))))) := by
  unfold dyN; lib_ring

variable (O : OrdR K)
include O

theorem dy_lip_pt (c s r : Nat → R) (n : Nat) (M : R) (hM : O.nn M) (hM0 : M ≠ K.zero)
    (h1 : Le K O.toCone (K.mul (K.mul (c n) (K.add (s n) (r n))) (K.mul (c n) (K.add (s n) (r n)))) (K.mul M M))
    (h2 : Le K O.toCone (K.mul (K.mul (c (n + 1)) (s (n + 2))) (K.mul (c (n + 1)) (s (n + 2)))) (K.mul M M))
    (h3 : Le K O.toCone (K.mul (K.mul (c (n + 1)) (r (n + 1))) (K.mul (c (n + 1)) (r (n + 1)))) (K.mul M M)) :
    Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (s (n + 1)) (K.neg (r (n + 1))))
        (K.add (dyN K c s n) (K.neg (dyN K c r n)))))
      (K.add (K.add (K.mul M (K.add (K.mul (K.add (s n) (K.neg (r n))) (K.add (s n) (K.neg (r n))))
                                    (K.mul (K.add (s (n + 1)) (K.neg (r (n + 1)))) (K.add (s (n + 1)) (K.neg (r (n + 1)))))))
                     (K.mul M (K.add (K.mul (K.add (s (n + 1)) (K.neg (r (n + 1)))) (K.add (s (n + 1)) (K.neg (r (n + 1)))))
                                     (K.mul (K.add (s (n + 1)) (K.neg (r (n + 1)))) (K.add (s (n + 1)) (K.neg (r (n + 1))))))))
        (K.mul M (K.add (K.mul (K.add (s (n + 1)) (K.neg (r (n + 1)))) (K.add (s (n + 1)) (K.neg (r (n + 1)))))
                        (K.mul (K.add (s (n + 2)) (K.neg (r (n + 2)))) (K.add (s (n + 2)) (K.neg (r (n + 2)))))))) := by
  rw [dy_diff]
  generalize K.add (s n) (K.neg (r n)) = d0
  generalize K.add (s (n + 1)) (K.neg (r (n + 1))) = d1
  generalize K.add (s (n + 2)) (K.neg (r (n + 2))) = d2
  generalize hX1 : K.mul (c n) (K.add (s n) (r n)) = X1 at h1
  generalize hX2 : K.mul (c (n + 1)) (s (n + 2)) = X2 at h2
  generalize hX3 : K.mul (c (n + 1)) (r (n + 1)) = X3 at h3
  have n2 : Le K O.toCone (K.mul (K.neg X2) (K.neg X2)) (K.mul M M) := by
    rw [show K.mul (K.neg X2) (K.neg X2) = K.mul X2 X2 by lib_ring]; exact h2
  have n3 : Le K O.toCone (K.mul (K.neg X3) (K.neg X3)) (K.mul M M) := by
    rw [show K.mul (K.neg X3) (K.neg X3) = K.mul X3 X3 by lib_ring]; exact h3
  have y1 := young_m K O M X1 d0 d1 hM hM0 h1
  have y2 := young_m K O M (K.neg X2) d1 d1 hM hM0 n2
  have y3 := young_m K O M (K.neg X3) d1 d2 hM hM0 n3
  have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ y1 y2) y3
  have e : K.mul (K.add K.one K.one) (K.mul d1 (K.add (K.add (K.mul X1 d0) (K.neg (K.mul X2 d1))) (K.neg (K.mul X3 d2))))
      = K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul d0 d1) X1))
          (K.mul (K.add K.one K.one) (K.mul (K.mul d1 d1) (K.neg X2))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul d1 d2) (K.neg X3))) := by lib_ring
  rw [e]; exact s

end Gen

end DyLip

#print axioms DyLip.dy_diff
#print axioms DyLip.dy_lip_pt
