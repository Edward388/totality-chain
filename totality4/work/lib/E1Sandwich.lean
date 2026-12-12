/-
  lib/E1Sandwich.lean — T46 shared library: e_1^k between k! e_k and k! h_k.

    e1_sandwich   x_i ≥ 0:  k! e_k ≤ e_1^k ≤ k! h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHE1

namespace LibE1Sandwich
open DetChain LibRing LibNewton YMChain LibHDual

variable {R : Type} (K : CRing R) (O : ORing K)

theorem e1_sandwich (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (K.mul (LibMaclaurinN.fct K k) (esym K l k)) (pw K (esym K l 1) k) ∧
    O.le (pw K (esym K l 1) k) (K.mul (LibMaclaurinN.fct K k) (hh K l k)) :=
  ⟨LibEsymE1.fact_ek K O l hx k, LibHHE1.hh_fact K O l hx k⟩

end LibE1Sandwich

#print axioms LibE1Sandwich.e1_sandwich
