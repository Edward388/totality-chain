/-
  lang/PLCongr — LGL Shimura step, piece E10 (a general splitting tool for generated polynomial certificates). The
  value of a PL expression depends on its parts only through their values, and products distribute over sums:
      add_c, mul_c, neg_c      (congruence of evalL under PL.add, PL.mul, PL.neg)
      mul_add_c                (a (b + c) has the value of a b + a c)
  A generator replaces any large sub-expression by a literal polynomial with the same value and proves the whole
  identity in pieces, keeping each expansion checked by lang/PolyRefl4.refl_lit small.
    add_c, mul_c, neg_c, mul_add_c
  Lean 4 core plus lang/PolyRefl4 and lib.RingTac; proofs by rw and lib_ring, no axioms.
-/
import lang.PolyRefl4
import lib.RingTac

namespace PLCongr

open DetChain LibRing PolyRefl1 PolyRefl2 PolyRefl4

section
variable {R : Type} (K : CRing R) (env : Nat → R)

theorem add_c (a a' b b' : PL) (ha : evalL K env a = evalL K env a') (hb : evalL K env b = evalL K env b') :
    evalL K env (PL.add a b) = evalL K env (PL.add a' b') := by
  show K.add (evalL K env a) (evalL K env b) = K.add (evalL K env a') (evalL K env b')
  rw [ha, hb]

theorem mul_c (a a' b b' : PL) (ha : evalL K env a = evalL K env a') (hb : evalL K env b = evalL K env b') :
    evalL K env (PL.mul a b) = evalL K env (PL.mul a' b') := by
  show K.mul (evalL K env a) (evalL K env b) = K.mul (evalL K env a') (evalL K env b')
  rw [ha, hb]

theorem neg_c (a a' : PL) (ha : evalL K env a = evalL K env a') :
    evalL K env (PL.neg a) = evalL K env (PL.neg a') := by
  show K.neg (evalL K env a) = K.neg (evalL K env a')
  rw [ha]

theorem mul_add_c (a b c : PL) :
    evalL K env (PL.mul a (PL.add b c)) = evalL K env (PL.add (PL.mul a b) (PL.mul a c)) := by
  show K.mul (evalL K env a) (K.add (evalL K env b) (evalL K env c))
    = K.add (K.mul (evalL K env a) (evalL K env b)) (K.mul (evalL K env a) (evalL K env c))
  lib_ring

end

end PLCongr

#print axioms PLCongr.add_c
#print axioms PLCongr.mul_c
#print axioms PLCongr.neg_c
#print axioms PLCongr.mul_add_c
