/-
  lib/HeckeCheck2.lean — T46 shared library (G2449, for agent1 T48 (Hecke relations of the CM forms)):
  decided samples of the proved relations (lib/ApqMult.a_mult, lib/ASq.a_sq, lib/AZero, lib/InertA) for
    d = 11 (K = 3): a(15) = a(3) a(5), a(9) = a(3)² − 3, a(2) = 0, a(4) = (−2, 0), a(11) = 0
    d = 19 (K = 5): a(35) = a(5) a(7), a(25) = a(5)² − 5, a(19) = 0, a(6) = 0
  Lean 4 core only, decided computations, no axioms.
-/
import lib.ASum

namespace LibHeckeCheck2
open LibASum LibPowCover LibHeckeS

theorem checks11 :
    aS 1 10 15 = mul 3 (aS 1 10 3) (aS 1 10 5) ∧ aS 1 10 9 = add (mul 3 (aS 1 10 3) (aS 1 10 3)) (-3, 0) ∧
    aS 1 10 2 = (0, 0) ∧ aS 1 10 4 = (-2, 0) ∧ aS 1 10 11 = (0, 0) := by
  decide +kernel

theorem checks19 :
    aS 3 18 35 = mul 5 (aS 3 18 5) (aS 3 18 7) ∧ aS 3 18 25 = add (mul 5 (aS 3 18 5) (aS 3 18 5)) (-5, 0) ∧
    aS 3 18 19 = (0, 0) ∧ aS 3 18 6 = (0, 0) := by
  decide +kernel

end LibHeckeCheck2

#print axioms LibHeckeCheck2.checks11
#print axioms LibHeckeCheck2.checks19
