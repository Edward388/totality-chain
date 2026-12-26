/-
  lib/EisBridge.lean — T46 shared library (G1505, agent1 T51): the Eisenstein series in lib are instances of EisGen.e.

    sig_is_e     σ_k = e(d ↦ d^k, 1)                       (definitional)
    s_is_e       EisLevel.s q = e(gq q, 1)                  (definitional)
    idk_cmult, one1_cmult, cw_cmult   the characters involved are completely multiplicative
    ekchi_eig    E_k^(χ,ψ) := e(d ↦ χ(d)d^k, ψ) is a T_p-eigenvector with factor χ(p)ψ(p)p^k, eigenvalue χ(p)p^k + ψ(p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EisGen
import lib.EisLevel
import lib.HeckeSigmaK

namespace LibEisBridge
open DetChain LibRing LibHeckeOp LibPrimePow

variable {R : Type} (K : CRing R)

theorem sig_is_e (k n : Nat) : LibDivFun.sig K k n = LibEisGen.e K (LibDivFun.idk K k) (LibDivFun.one1 K) n := rfl

theorem s_is_e (q n : Nat) : LibEisLevel.s K q n = LibEisGen.e K (LibEisLevel.gq K q) (LibDivFun.one1 K) n := rfl

theorem idk_cmult (k : Nat) : LibDirTwist.CMult K (LibDivFun.idk K k) :=
  ⟨LibHeckeSigmaK.idk_one K k, LibHeckeSigmaK.idk_mul K k⟩

theorem one1_cmult : LibDirTwist.CMult K (LibDivFun.one1 K) :=
  ⟨rfl, fun _ _ => by show K.one = K.mul K.one K.one; lib_ring⟩

theorem cw_cmult (χ : Nat → R) (hχ : LibDirTwist.CMult K χ) (k : Nat) : LibDirTwist.CMult K (LibHeckeRelTwist.cw K χ k) :=
  ⟨LibHeckeRelTwist.cw_one K χ hχ.1 k, LibHeckeRelTwist.cw_mul K χ hχ.2 k⟩

theorem ekchi_eig (χ ψ : Nat → R) (hχ : LibDirTwist.CMult K χ) (hψ : LibDirTwist.CMult K ψ) (k : Nat) :
    ∀ p, Prime p → ∀ n, hk K p (K.mul (LibHeckeRelTwist.cw K χ k p) (ψ p)) (LibEisGen.e K (LibHeckeRelTwist.cw K χ k) ψ) n
      = K.mul (K.add (LibHeckeRelTwist.cw K χ k p) (ψ p)) (LibEisGen.e K (LibHeckeRelTwist.cw K χ k) ψ n) :=
  fun p hp n => by
    rw [← LibEisGen.e_prime K _ ψ (cw_cmult K χ hχ k) hψ hp]
    exact LibEisGen.e_eig K _ ψ (cw_cmult K χ hχ k) hψ p hp n

end LibEisBridge

#print axioms LibEisBridge.sig_is_e
#print axioms LibEisBridge.s_is_e
#print axioms LibEisBridge.idk_cmult
#print axioms LibEisBridge.one1_cmult
#print axioms LibEisBridge.cw_cmult
#print axioms LibEisBridge.ekchi_eig
