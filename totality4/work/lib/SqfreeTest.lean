/-
  lib/SqfreeTest.lean — T46 shared library: the discriminant test for squarefreeness over a field.
  For f monic of degree m' + 1 over a field (decidable equality):
    Res_(m')(f, f') ≠ 0  ↔  a f + b f' = 1 for some a, b          (lib/ResCoprime.res_ne_iff with g = f')
    Res_(m')(h² q, (h² q)') = 0                                    (lib/ResRepeated), so a squarefree test
  that succeeds rules out repeated monic factors.
    sqfree_iff        the equivalence
    sqfree_no_rep     Bezout 1 with f' ⇒ f is not h² q (h, q monic)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResRepeated

namespace LibSqfreeTest
open DetChain LibRing LibDet LibPoly LibSylvRes LibPolyDer LibResCoprime

variable {R : Type} (K : CRing R) [DecidableEq R] (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R)
  (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hK h10 hinv in
/-- **Over a field: Res(f, f') ≠ 0 ↔ f and f' are Bezout-coprime.** -/
theorem sqfree_iff (m' : Nat) (f : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one) :
    det K (m' + (m' + 1)) (sylv K m' f (der K f)) ≠ K.zero ↔ ∃ a b : List R, CEq K (addP K (mulP K a f) (mulP K b (der K f))) [K.one] :=
  res_ne_iff K hK h10 inv hinv m' m' f (der K f) hf hm (Nat.le_of_eq (len_der K m' f hf))

include hK h10 hinv in
/-- **Bezout 1 with f' rules out a repeated monic factor.** -/
theorem sqfree_no_rep (p r : Nat) (h q : List R) (hh : h.length = p + 2) (hm : cf K h (p + 1) = K.one)
    (hq : q.length = r + 2) (hqm : cf K q (r + 1) = K.one)
    (hb : ∃ a b : List R, CEq K (addP K (mulP K a (mulP K h (mulP K h q))) (mulP K b (der K (mulP K h (mulP K h q))))) [K.one]) :
    False := by
  have ha := LibResMulFirstAll.monic_mul K p r h q hh hq hm hqm
  have hf := LibResMulFirstAll.monic_mul K p (p + r + 1) h (mulP K h q) hh ha.1 hm ha.2
  have hne := (sqfree_iff K hK h10 inv hinv (p + (p + r + 1) + 1) _ hf.1 hf.2).2 hb
  have e := LibResRepeated.res_repeated K p r h q hh hm hq hqm
  rw [show p + p + r + 2 = p + (p + r + 1) + 1 by lib_nat] at e
  exact hne e

end LibSqfreeTest

#print axioms LibSqfreeTest.sqfree_iff
#print axioms LibSqfreeTest.sqfree_no_rep
