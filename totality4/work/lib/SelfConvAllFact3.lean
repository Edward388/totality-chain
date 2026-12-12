/-
  lib/SelfConvAllFact3.lean — T46 shared library (G1415): k!·C(m+k, m) = (m+1)(m+2)⋯(m+k) for k = 17, 18 (continues SelfConvAllFact2)
  (castN images; induction on m with Pascal's rule, generator certs/g61_r2/gen_allfact.py). Used by the every-weight files SelfConvAllR*.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingZ
import lib.Binom
import lib.SelfConvAllFact2

namespace LibSelfConvAllFact
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem fact17 : ∀ m, K.mul (castN K 355687428096000) (castN K (LibBinom.C (m + 17) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10))) (K.add (castN K m) (castN K 11))) (K.add (castN K m) (castN K 12))) (K.add (castN K m) (castN K 13))) (K.add (castN K m) (castN K 14))) (K.add (castN K m) (castN K 15))) (K.add (castN K m) (castN K 16))) (K.add (castN K m) (castN K 17)))
  | 0 => by
    rw [show LibBinom.C (0 + 17) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 17) (m + 1) = LibBinom.C (m + 17) m + LibBinom.C (m + 1 + 16) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 17) m) (LibBinom.C (m + 1 + 16) (m + 1))]
    have ih := fact17 m
    have hp := fact16 K (m + 1)
    rw [show K.mul (castN K 355687428096000) (K.add (castN K (LibBinom.C (m + 17) m)) (castN K (LibBinom.C (m + 1 + 16) (m + 1))))
        = K.add (K.mul (castN K 355687428096000) (castN K (LibBinom.C (m + 17) m)))
            (K.mul (castN K 17) (K.mul (castN K 20922789888000) (castN K (LibBinom.C (m + 1 + 16) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact18 : ∀ m, K.mul (castN K 6402373705728000) (castN K (LibBinom.C (m + 18) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10))) (K.add (castN K m) (castN K 11))) (K.add (castN K m) (castN K 12))) (K.add (castN K m) (castN K 13))) (K.add (castN K m) (castN K 14))) (K.add (castN K m) (castN K 15))) (K.add (castN K m) (castN K 16))) (K.add (castN K m) (castN K 17))) (K.add (castN K m) (castN K 18)))
  | 0 => by
    rw [show LibBinom.C (0 + 18) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 18) (m + 1) = LibBinom.C (m + 18) m + LibBinom.C (m + 1 + 17) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 18) m) (LibBinom.C (m + 1 + 17) (m + 1))]
    have ih := fact18 m
    have hp := fact17 K (m + 1)
    rw [show K.mul (castN K 6402373705728000) (K.add (castN K (LibBinom.C (m + 18) m)) (castN K (LibBinom.C (m + 1 + 17) (m + 1))))
        = K.add (K.mul (castN K 6402373705728000) (castN K (LibBinom.C (m + 18) m)))
            (K.mul (castN K 18) (K.mul (castN K 355687428096000) (castN K (LibBinom.C (m + 1 + 17) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

end LibSelfConvAllFact

#print axioms LibSelfConvAllFact.fact17
#print axioms LibSelfConvAllFact.fact18
