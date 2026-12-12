/-
  lib/PtLinSep.lean — T46 shared library: an additive polynomial whose linear coefficient c_0 is a unit is
  square-free in characteristic p:
    lin_cert       c_0 d = 1 ⇒ 0 · L + d · L' = 1
    lin_simple     every root a of L is simple: L'(a) ≠ 0   (1 ≠ 0)
    lin_no_square  L has no factor (x − a)^2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtLinDer

namespace LibPtLinSep
open DetChain LibRing LibPoly LibSylvRes LibPolyCRing LibPolyEv LibPtDer LibPtFactor LibPtLinT

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)
  (c0 d : R) (cs : List R) (hd : K.mul c0 d = K.one)

include hc hd in
/-- **Square-free certificate** for c_0 x + c_1 x^p + … with c_0 a unit. -/
theorem lin_cert : (polyR K).add ((polyR K).mul (polyR K).zero (addT K k (c0 :: cs)))
    ((polyR K).mul (Cp K d) (derT K (addT K k (c0 :: cs)))) = (polyR K).one := by
  rw [LibPtLinDer.derT_addT K k hc (c0 :: cs)]
  show (polyR K).add ((polyR K).mul (polyR K).zero _) ((polyR K).mul (Cp K d) (Cp K c0)) = (polyR K).one
  rw [LibPtChebDemo.Cp_mul, show K.mul d c0 = K.one by rw [← hd]; lib_ring, LibPtPow.Cp_one]
  generalize addT K k (c0 :: cs) = f; lib_ring

include hc hd in
theorem lin_simple (h10 : K.one ≠ K.zero) (a : R) (h : evP K a (addT K k (c0 :: cs)) = K.zero) :
    evP K a (derT K (addT K k (c0 :: cs))) ≠ K.zero :=
  LibPtSqfree.simple_root K h10 _ _ _ (lin_cert K k hc c0 d cs hd) a h

include hc hd in
theorem lin_no_square (h10 : K.one ≠ K.zero) (a : R) (g : Pt K)
    (h : addT K k (c0 :: cs) = (polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g) : False :=
  LibPtSqfree.no_double_factor K h10 _ _ _ (lin_cert K k hc c0 d cs hd) a g h

end LibPtLinSep

#print axioms LibPtLinSep.lin_cert
#print axioms LibPtLinSep.lin_simple
#print axioms LibPtLinSep.lin_no_square
