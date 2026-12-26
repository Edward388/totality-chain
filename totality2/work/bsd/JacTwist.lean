/-
  bsd/JacTwist.lean — T39 goal BB-1f-1 (the twist rule of the Jacobsthal sum, first step of the Hasse bound for E32):
  for p = 2m + 3 prime and the Jacobsthal sum phi(n) = sum_x ((x (x^2 + n))/p) (so a_p(E32) = -phi(-1)),
      phi(n t^2) = (t/p) phi(n)       for t /= 0                                                     (phi_twist)
  by the substitution x -> t x (lib/CharSum.char_sum_unit), (t x)((t x)^2 + n t^2) = t^3 x (x^2 + n),
  multiplicativity of the Legendre symbol (lib/CharSum.leg_isChar) and e^3 = e for e in {0, 1, -1}.
    phi, cube, pt, phi_twist
  Lean 4 core plus bsd/ApHasse32, lib/CharSum. Proofs by hand.
-/
import bsd.ApHasse32
import lib.CharSum

namespace JacTwist
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibChar

/-- The Jacobsthal sum phi(n) = sum_x ((x (x^2 + n))/p). -/
def phi (m : Nat) (n : ZN (k m)) : Int :=
  sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) n))) (allZN m)

theorem cube (a : Int) (h : a = 0 ∨ a = 1 ∨ a = -1) : ZK.mul a (ZK.mul a a) = a := by
  cases h with
  | inl h => subst h; rfl
  | inr h =>
    cases h with
    | inl h => subst h; rfl
    | inr h => subst h; rfl

theorem pt (m : Nat) (hp : Prime1 (k m)) (n t a : ZN (k m)) :
    leg m ((znR (k m)).mul ((znR (k m)).mul t a) ((znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul t a)
        ((znR (k m)).mul t a)) ((znR (k m)).mul n ((znR (k m)).mul t t))))
      = ZK.mul (leg m t) (leg m ((znR (k m)).mul a ((znR (k m)).add ((znR (k m)).mul a a) n))) := by
  have e : (znR (k m)).mul ((znR (k m)).mul t a) ((znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul t a)
        ((znR (k m)).mul t a)) ((znR (k m)).mul n ((znR (k m)).mul t t)))
      = (znR (k m)).mul ((znR (k m)).mul t ((znR (k m)).mul t t))
          ((znR (k m)).mul a ((znR (k m)).add ((znR (k m)).mul a a) n)) := by
    lib_ring
  rw [e, (leg_isChar m hp).mul ((znR (k m)).mul t ((znR (k m)).mul t t))
      ((znR (k m)).mul a ((znR (k m)).add ((znR (k m)).mul a a) n)),
    (leg_isChar m hp).mul t ((znR (k m)).mul t t), (leg_isChar m hp).mul t t]
  exact congrArg (fun z => ZK.mul z (leg m ((znR (k m)).mul a ((znR (k m)).add ((znR (k m)).mul a a) n))))
    (cube (leg m t) (leg_cases m t))

/-- **The twist rule phi(n t^2) = (t/p) phi(n).** -/
theorem phi_twist (m : Nat) (hp : Prime1 (k m)) (n t : ZN (k m)) (ht : t ≠ (znR (k m)).zero) :
    phi m ((znR (k m)).mul n ((znR (k m)).mul t t)) = ZK.mul (leg m t) (phi m n) := by
  unfold phi
  have e := char_sum_unit m hp LibInt.intR t ht
    (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) ((znR (k m)).mul n ((znR (k m)).mul t t)))))
  refine e.symm.trans ?_
  rw [mul_sum]
  exact sum_ext ZK _ _ (fun a => pt m hp n t a) (allZN m)

end JacTwist

#print axioms JacTwist.phi
#print axioms JacTwist.cube
#print axioms JacTwist.pt
#print axioms JacTwist.phi_twist
