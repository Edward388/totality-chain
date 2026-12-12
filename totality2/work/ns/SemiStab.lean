/-
  ns/SemiStab.lean — T37 cycle 820 (goal G531): one-step stability of the semi-implicit scheme in the data, per
  mode, over any ring with a positive cone (ℚ included): if a' and b' are the next states from a and b,
    a' − a = −x(a' + a) + h·Na,   b' − b = −x(b' + b) + h·Nb,   x ≥ 0,
  then d = a − b, d' = a' − b' satisfy
    (1 + x)²·d'² ≤ 2(1 + x)²·d² + 2h²(Na − Nb)².
  (The difference solves the same forced step with forcing Na − Nb; ForcedDamp.)

  Lean 4 core plus ns/ForcedDamp (forced_damp), lib/RingTac.
    diff_forced   d' − d = −x(d' + d) + h(Na − Nb)
    semi_stab     the inequality
-/
import ns.ForcedDamp

namespace SemiStab
open DetChain NSChain LibRing DyadicLarge MidRecover ForcedDamp

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem diff_forced (a b a' b' x h Na Nb : R)
    (s1 : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) (K.mul h Na))
    (s2 : K.add b' (K.neg b) = K.add (K.neg (K.mul x (K.add b' b))) (K.mul h Nb)) :
    K.add (K.add a' (K.neg b')) (K.neg (K.add a (K.neg b)))
      = K.add (K.neg (K.mul x (K.add (K.add a' (K.neg b')) (K.add a (K.neg b))))) (K.mul h (K.add Na (K.neg Nb))) := by
  have t : K.add (K.add a' (K.neg b')) (K.neg (K.add a (K.neg b)))
      = K.add (K.add (K.neg (K.mul x (K.add (K.add a' (K.neg b')) (K.add a (K.neg b))))) (K.mul h (K.add Na (K.neg Nb))))
        (K.add (K.add (K.add a' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add a' a))) (K.mul h Na))))
          (K.neg (K.add (K.add b' (K.neg b)) (K.neg (K.add (K.neg (K.mul x (K.add b' b))) (K.mul h Nb)))))) := by lib_ring
  exact t.trans (by rw [s1, s2]; lib_ring)

theorem semi_stab (a b a' b' x h Na Nb : R) (hx : P.nn x)
    (s1 : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) (K.mul h Na))
    (s2 : K.add b' (K.neg b) = K.add (K.neg (K.mul x (K.add b' b))) (K.mul h Nb)) :
    Le K P (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul (K.add a' (K.neg b')) (K.add a' (K.neg b'))))
      (K.add (two K (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b)))))
        (two K (K.mul (K.mul h (K.add Na (K.neg Nb))) (K.mul h (K.add Na (K.neg Nb)))))) :=
  forced_damp K P (K.add a (K.neg b)) (K.add a' (K.neg b')) x (K.mul h (K.add Na (K.neg Nb))) hx
    (diff_forced K a b a' b' x h Na Nb s1 s2)

end Gen

end SemiStab

#print axioms SemiStab.diff_forced
#print axioms SemiStab.semi_stab
