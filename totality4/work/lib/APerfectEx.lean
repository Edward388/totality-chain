/-
  lib/APerfectEx.lean — T46 shared library (for agent1/agent2 (examples of Euclid's perfect numbers)):
    perfect6, perfect28, perfect496, perfect8128     σ(n) = 2n for n = 6, 28, 496, 8128
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfect
import lib.PrimeBridge

namespace LibAPerfectEx
open DetChain LibInt

theorem perfect6 : LibDivFun.sig intR 1 6 = 2 * 6 :=
  LibAPerfect.euclid_perfect (a := 1) (q := 3) (LibPrimeB.prime_of_isPrimeB (by decide)) rfl

theorem perfect28 : LibDivFun.sig intR 1 28 = 2 * 28 :=
  LibAPerfect.euclid_perfect (a := 2) (q := 7) (LibPrimeB.prime_of_isPrimeB (by decide)) rfl

theorem perfect496 : LibDivFun.sig intR 1 496 = 2 * 496 :=
  LibAPerfect.euclid_perfect (a := 4) (q := 31) (LibPrimeB.prime_of_isPrimeB (by decide)) rfl

theorem perfect8128 : LibDivFun.sig intR 1 8128 = 2 * 8128 :=
  LibAPerfect.euclid_perfect (a := 6) (q := 127) (LibPrimeB.prime_of_isPrimeB (by decide)) rfl

end LibAPerfectEx

#print axioms LibAPerfectEx.perfect6
#print axioms LibAPerfectEx.perfect28
#print axioms LibAPerfectEx.perfect496
#print axioms LibAPerfectEx.perfect8128
