/-
  lib/HeckeCheck3.lean — T46 shared library (G2459, for agent1 T48 (Hecke relations of the CM forms)):
  decided samples of lib/APn.a_pn and lib/ASq.a_sq for the larger discriminants (heavy kernel computation, Kamiak):
    d = 43 (K = 11): a(143) = a(11) a(13), a(121) = a(11)² − 11
    d = 67 (K = 17): a(323) = a(17) a(19)
  Lean 4 core only, decided computations, no axioms.
-/
import lib.ASum

set_option maxHeartbeats 0

namespace LibHeckeCheck3
open LibASum LibPowCover LibHeckeS

theorem check43a : aS 9 42 143 = mul 11 (aS 9 42 11) (aS 9 42 13) := by decide +kernel
theorem check43b : aS 9 42 121 = add (mul 11 (aS 9 42 11) (aS 9 42 11)) (-11, 0) := by decide +kernel
theorem check67 : aS 15 66 323 = mul 17 (aS 15 66 17) (aS 15 66 19) := by decide +kernel

end LibHeckeCheck3

#print axioms LibHeckeCheck3.check43a
#print axioms LibHeckeCheck3.check43b
#print axioms LibHeckeCheck3.check67
