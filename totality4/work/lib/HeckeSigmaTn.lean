/-
  lib/HeckeSigmaTn.lean — T46 shared library (G1485, agent1 T51): σ_k is an eigenvector of every T_n.

    sigk_tn   (T_n σ_k)(x) = σ_k(n)·σ_k(x)     (0 < n, x; factor c(d) = d^k; any commutative ring)
  i.e. the Eisenstein series of weight k + 1 is a Hecke eigenform with eigenvalues σ_k(n).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeSigmaK
import lib.HeckeOpMul

namespace LibHeckeSigmaTn
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem sigk_tn (k : Nat) {n x : Nat} (hn : 0 < n) (hx : 0 < x) :
    LibHeckeOpMul.T K (LibDivFun.idk K k) n (LibDivFun.sig K k) x = K.mul (LibDivFun.sig K k n) (LibDivFun.sig K k x) :=
  LibHeckeTn.tn_eig K (LibDivFun.idk K k) (LibDivFun.sig K k) (LibHeckeSigmaK.sigk_eig K k) (LibHeckeSigmaK.sigk_one K k)
    (LibHeckeSigmaK.idk_one K k) (LibHeckeSigmaK.idk_mul K k) hn hx

end LibHeckeSigmaTn

#print axioms LibHeckeSigmaTn.sigk_tn
