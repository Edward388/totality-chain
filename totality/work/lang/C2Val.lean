/-
  lang/C2Val — T51 / G4 (b1) at all n, (pp2) base case at p = 2 (outside lang/CountP, which is for odd p):
    c_two   C(2) = #{(a, b) ∈ (ℤ/2)² : a² + ab + 3b² + 1 ≡ 0} = 3 = 2 − χ(2)   (2 is inert, χ(2) = −1)
  Concrete count by rfl.  Lean 4 core only, no axioms.
-/
import lang.CMult

namespace C2Val

theorem c_two : CMult.C 1 = 3 := rfl

end C2Val

#print axioms C2Val.c_two
