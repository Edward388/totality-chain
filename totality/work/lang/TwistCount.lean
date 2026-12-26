/-
  lang/TwistCount — LGL Shimura step, piece E9 (point counts of the quadratic twist over all extensions). If the
  curve has Frobenius trace a over F_q, its quadratic twist has trace −a (lang/QuadTwist), with Weil numbers −α, −β.
  With sg n = (−1)^n:
      s_n(−a, q) = (−1)^n s_n(a, q)                                  (s_neg)
  so over F_(q^n) the twist has the same count for even n and the mirror count for odd n:
      n even:  s_n(−a, q) = s_n(a, q)                                (s_neg_even)
      n odd:   s_n(a, q) + s_n(−a, q) = 0                            (s_neg_odd)
  and N_n + N'_n = 2 (q^n + 1) for odd n (count_odd), with N_n = q^n + 1 − s_n.
    sg, sg_two, s_neg_pair, s_neg, sg_even, s_neg_even, s_neg_odd, count_odd
  Lean 4 core plus lang/FrobBase; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobBase

namespace TwistCount

open DetChain LibRing FrobTrace2 FrobWeil

section
variable {R : Type} (K : CRing R)

/-- sg n = (−1)^n. -/
def sg : Nat → R
  | 0 => K.one
  | n + 1 => K.neg (sg n)

theorem sg_two (n : Nat) : sg K (n + 2) = sg K n := by
  show K.neg (K.neg (sg K n)) = sg K n
  lib_ring

theorem s_neg_pair (a q : R) : ∀ n, sN K (K.neg a) q n = K.mul (sg K n) (sN K a q n)
    ∧ sN K (K.neg a) q (n + 1) = K.mul (sg K (n + 1)) (sN K a q (n + 1))
  | 0 => by
    constructor
    · show K.add K.one K.one = K.mul K.one (K.add K.one K.one)
      lib_ring
    · show K.neg a = K.mul (K.neg K.one) a
      lib_ring
  | n + 1 => by
    obtain ⟨h0, h1⟩ := s_neg_pair a q n
    refine ⟨h1, ?_⟩
    show K.add (K.mul (K.neg a) (sN K (K.neg a) q (n + 1))) (K.neg (K.mul q (sN K (K.neg a) q n)))
      = K.mul (sg K (n + 2)) (K.add (K.mul a (sN K a q (n + 1))) (K.neg (K.mul q (sN K a q n))))
    rw [h0, h1, sg_two K n]
    show K.add (K.mul (K.neg a) (K.mul (K.neg (sg K n)) (sN K a q (n + 1)))) (K.neg (K.mul q (K.mul (sg K n) (sN K a q n))))
      = K.mul (sg K n) (K.add (K.mul a (sN K a q (n + 1))) (K.neg (K.mul q (sN K a q n))))
    lib_ring

/-- **s_n(−a, q) = (−1)^n s_n(a, q).** -/
theorem s_neg (a q : R) (n : Nat) : sN K (K.neg a) q n = K.mul (sg K n) (sN K a q n) :=
  (s_neg_pair K a q n).1

theorem sg_even : ∀ k, sg K (2 * k) = (K.one : R)
  | 0 => rfl
  | k + 1 => by
    show sg K (2 * k + 2) = K.one
    rw [sg_two K (2 * k), sg_even k]

/-- **for even n the twist has the same trace.** -/
theorem s_neg_even (a q : R) (k : Nat) : sN K (K.neg a) q (2 * k) = sN K a q (2 * k) := by
  rw [s_neg K a q (2 * k), sg_even K k]
  lib_ring

/-- **for odd n the traces are opposite.** -/
theorem s_neg_odd (a q : R) (k : Nat) : K.add (sN K a q (2 * k + 1)) (sN K (K.neg a) q (2 * k + 1)) = K.zero := by
  rw [s_neg K a q (2 * k + 1)]
  show K.add (sN K a q (2 * k + 1)) (K.mul (K.neg (sg K (2 * k))) (sN K a q (2 * k + 1))) = K.zero
  rw [sg_even K k]
  lib_ring

/-- **N_n + N'_n = 2 (q^n + 1) for odd n**, with N_n = Q + 1 − s_n. -/
theorem count_odd (a q Q : R) (k : Nat) :
    K.add (K.add (K.add Q K.one) (K.neg (sN K a q (2 * k + 1)))) (K.add (K.add Q K.one) (K.neg (sN K (K.neg a) q (2 * k + 1))))
      = K.mul (K.add K.one K.one) (K.add Q K.one) := by
  have h := s_neg_odd K a q k
  have e : K.add (K.add (K.add Q K.one) (K.neg (sN K a q (2 * k + 1)))) (K.add (K.add Q K.one) (K.neg (sN K (K.neg a) q (2 * k + 1))))
      = K.add (K.mul (K.add K.one K.one) (K.add Q K.one)) (K.neg (K.add (sN K a q (2 * k + 1)) (sN K (K.neg a) q (2 * k + 1)))) := by
    lib_ring
  rw [e, h]
  lib_ring

end

end TwistCount

#print axioms TwistCount.sg
#print axioms TwistCount.sg_two
#print axioms TwistCount.s_neg_pair
#print axioms TwistCount.s_neg
#print axioms TwistCount.sg_even
#print axioms TwistCount.s_neg_even
#print axioms TwistCount.s_neg_odd
#print axioms TwistCount.count_odd
