/-
  lib/SelfConvAllFact.lean — T46 shared library (G1407): k!·C(m+k, m) = (m+1)(m+2)⋯(m+k) in any commutative ring, k ≤ 14
  (castN images; induction on m with Pascal's rule, generator certs/g61_r2/gen_allfact.py). Used by the every-weight files SelfConvAllR*.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingZ
import lib.Binom

namespace LibSelfConvAllFact
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem C_self : ∀ n, LibBinom.C n n = 1
  | 0 => rfl
  | n + 1 => by
    show LibBinom.C n n + LibBinom.C n (n + 1 + 0) = 1
    rw [C_self n, LibBinom.C_gt n 0]

theorem fact0 (m : Nat) : K.mul (castN K 1) (castN K (LibBinom.C (m + 0) m)) = K.one := by
  show K.mul (castN K 1) (castN K (LibBinom.C m m)) = K.one
  rw [C_self m]; lib_ringz

theorem fact1 : ∀ m, K.mul (castN K 1) (castN K (LibBinom.C (m + 1) m)) = (K.add (castN K m) (castN K 1))
  | 0 => by
    rw [show LibBinom.C (0 + 1) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 1) (m + 1) = LibBinom.C (m + 1) m + LibBinom.C (m + 1 + 0) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 1) m) (LibBinom.C (m + 1 + 0) (m + 1))]
    have ih := fact1 m
    have hp := fact0 K (m + 1)
    rw [show K.mul (castN K 1) (K.add (castN K (LibBinom.C (m + 1) m)) (castN K (LibBinom.C (m + 1 + 0) (m + 1))))
        = K.add (K.mul (castN K 1) (castN K (LibBinom.C (m + 1) m)))
            (K.mul (castN K 1) (K.mul (castN K 1) (castN K (LibBinom.C (m + 1 + 0) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact2 : ∀ m, K.mul (castN K 2) (castN K (LibBinom.C (m + 2) m)) = (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2)))
  | 0 => by
    rw [show LibBinom.C (0 + 2) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 2) (m + 1) = LibBinom.C (m + 2) m + LibBinom.C (m + 1 + 1) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 2) m) (LibBinom.C (m + 1 + 1) (m + 1))]
    have ih := fact2 m
    have hp := fact1 K (m + 1)
    rw [show K.mul (castN K 2) (K.add (castN K (LibBinom.C (m + 2) m)) (castN K (LibBinom.C (m + 1 + 1) (m + 1))))
        = K.add (K.mul (castN K 2) (castN K (LibBinom.C (m + 2) m)))
            (K.mul (castN K 2) (K.mul (castN K 1) (castN K (LibBinom.C (m + 1 + 1) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact3 : ∀ m, K.mul (castN K 6) (castN K (LibBinom.C (m + 3) m)) = (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3)))
  | 0 => by
    rw [show LibBinom.C (0 + 3) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 3) (m + 1) = LibBinom.C (m + 3) m + LibBinom.C (m + 1 + 2) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 3) m) (LibBinom.C (m + 1 + 2) (m + 1))]
    have ih := fact3 m
    have hp := fact2 K (m + 1)
    rw [show K.mul (castN K 6) (K.add (castN K (LibBinom.C (m + 3) m)) (castN K (LibBinom.C (m + 1 + 2) (m + 1))))
        = K.add (K.mul (castN K 6) (castN K (LibBinom.C (m + 3) m)))
            (K.mul (castN K 3) (K.mul (castN K 2) (castN K (LibBinom.C (m + 1 + 2) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact4 : ∀ m, K.mul (castN K 24) (castN K (LibBinom.C (m + 4) m)) = (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4)))
  | 0 => by
    rw [show LibBinom.C (0 + 4) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 4) (m + 1) = LibBinom.C (m + 4) m + LibBinom.C (m + 1 + 3) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 4) m) (LibBinom.C (m + 1 + 3) (m + 1))]
    have ih := fact4 m
    have hp := fact3 K (m + 1)
    rw [show K.mul (castN K 24) (K.add (castN K (LibBinom.C (m + 4) m)) (castN K (LibBinom.C (m + 1 + 3) (m + 1))))
        = K.add (K.mul (castN K 24) (castN K (LibBinom.C (m + 4) m)))
            (K.mul (castN K 4) (K.mul (castN K 6) (castN K (LibBinom.C (m + 1 + 3) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact5 : ∀ m, K.mul (castN K 120) (castN K (LibBinom.C (m + 5) m)) = (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5)))
  | 0 => by
    rw [show LibBinom.C (0 + 5) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 5) (m + 1) = LibBinom.C (m + 5) m + LibBinom.C (m + 1 + 4) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 5) m) (LibBinom.C (m + 1 + 4) (m + 1))]
    have ih := fact5 m
    have hp := fact4 K (m + 1)
    rw [show K.mul (castN K 120) (K.add (castN K (LibBinom.C (m + 5) m)) (castN K (LibBinom.C (m + 1 + 4) (m + 1))))
        = K.add (K.mul (castN K 120) (castN K (LibBinom.C (m + 5) m)))
            (K.mul (castN K 5) (K.mul (castN K 24) (castN K (LibBinom.C (m + 1 + 4) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact6 : ∀ m, K.mul (castN K 720) (castN K (LibBinom.C (m + 6) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6)))
  | 0 => by
    rw [show LibBinom.C (0 + 6) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 6) (m + 1) = LibBinom.C (m + 6) m + LibBinom.C (m + 1 + 5) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 6) m) (LibBinom.C (m + 1 + 5) (m + 1))]
    have ih := fact6 m
    have hp := fact5 K (m + 1)
    rw [show K.mul (castN K 720) (K.add (castN K (LibBinom.C (m + 6) m)) (castN K (LibBinom.C (m + 1 + 5) (m + 1))))
        = K.add (K.mul (castN K 720) (castN K (LibBinom.C (m + 6) m)))
            (K.mul (castN K 6) (K.mul (castN K 120) (castN K (LibBinom.C (m + 1 + 5) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact7 : ∀ m, K.mul (castN K 5040) (castN K (LibBinom.C (m + 7) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7)))
  | 0 => by
    rw [show LibBinom.C (0 + 7) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 7) (m + 1) = LibBinom.C (m + 7) m + LibBinom.C (m + 1 + 6) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 7) m) (LibBinom.C (m + 1 + 6) (m + 1))]
    have ih := fact7 m
    have hp := fact6 K (m + 1)
    rw [show K.mul (castN K 5040) (K.add (castN K (LibBinom.C (m + 7) m)) (castN K (LibBinom.C (m + 1 + 6) (m + 1))))
        = K.add (K.mul (castN K 5040) (castN K (LibBinom.C (m + 7) m)))
            (K.mul (castN K 7) (K.mul (castN K 720) (castN K (LibBinom.C (m + 1 + 6) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact8 : ∀ m, K.mul (castN K 40320) (castN K (LibBinom.C (m + 8) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8)))
  | 0 => by
    rw [show LibBinom.C (0 + 8) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 8) (m + 1) = LibBinom.C (m + 8) m + LibBinom.C (m + 1 + 7) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 8) m) (LibBinom.C (m + 1 + 7) (m + 1))]
    have ih := fact8 m
    have hp := fact7 K (m + 1)
    rw [show K.mul (castN K 40320) (K.add (castN K (LibBinom.C (m + 8) m)) (castN K (LibBinom.C (m + 1 + 7) (m + 1))))
        = K.add (K.mul (castN K 40320) (castN K (LibBinom.C (m + 8) m)))
            (K.mul (castN K 8) (K.mul (castN K 5040) (castN K (LibBinom.C (m + 1 + 7) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact9 : ∀ m, K.mul (castN K 362880) (castN K (LibBinom.C (m + 9) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9)))
  | 0 => by
    rw [show LibBinom.C (0 + 9) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 9) (m + 1) = LibBinom.C (m + 9) m + LibBinom.C (m + 1 + 8) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 9) m) (LibBinom.C (m + 1 + 8) (m + 1))]
    have ih := fact9 m
    have hp := fact8 K (m + 1)
    rw [show K.mul (castN K 362880) (K.add (castN K (LibBinom.C (m + 9) m)) (castN K (LibBinom.C (m + 1 + 8) (m + 1))))
        = K.add (K.mul (castN K 362880) (castN K (LibBinom.C (m + 9) m)))
            (K.mul (castN K 9) (K.mul (castN K 40320) (castN K (LibBinom.C (m + 1 + 8) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact10 : ∀ m, K.mul (castN K 3628800) (castN K (LibBinom.C (m + 10) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10)))
  | 0 => by
    rw [show LibBinom.C (0 + 10) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 10) (m + 1) = LibBinom.C (m + 10) m + LibBinom.C (m + 1 + 9) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 10) m) (LibBinom.C (m + 1 + 9) (m + 1))]
    have ih := fact10 m
    have hp := fact9 K (m + 1)
    rw [show K.mul (castN K 3628800) (K.add (castN K (LibBinom.C (m + 10) m)) (castN K (LibBinom.C (m + 1 + 9) (m + 1))))
        = K.add (K.mul (castN K 3628800) (castN K (LibBinom.C (m + 10) m)))
            (K.mul (castN K 10) (K.mul (castN K 362880) (castN K (LibBinom.C (m + 1 + 9) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact11 : ∀ m, K.mul (castN K 39916800) (castN K (LibBinom.C (m + 11) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10))) (K.add (castN K m) (castN K 11)))
  | 0 => by
    rw [show LibBinom.C (0 + 11) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 11) (m + 1) = LibBinom.C (m + 11) m + LibBinom.C (m + 1 + 10) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 11) m) (LibBinom.C (m + 1 + 10) (m + 1))]
    have ih := fact11 m
    have hp := fact10 K (m + 1)
    rw [show K.mul (castN K 39916800) (K.add (castN K (LibBinom.C (m + 11) m)) (castN K (LibBinom.C (m + 1 + 10) (m + 1))))
        = K.add (K.mul (castN K 39916800) (castN K (LibBinom.C (m + 11) m)))
            (K.mul (castN K 11) (K.mul (castN K 3628800) (castN K (LibBinom.C (m + 1 + 10) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact12 : ∀ m, K.mul (castN K 479001600) (castN K (LibBinom.C (m + 12) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10))) (K.add (castN K m) (castN K 11))) (K.add (castN K m) (castN K 12)))
  | 0 => by
    rw [show LibBinom.C (0 + 12) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 12) (m + 1) = LibBinom.C (m + 12) m + LibBinom.C (m + 1 + 11) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 12) m) (LibBinom.C (m + 1 + 11) (m + 1))]
    have ih := fact12 m
    have hp := fact11 K (m + 1)
    rw [show K.mul (castN K 479001600) (K.add (castN K (LibBinom.C (m + 12) m)) (castN K (LibBinom.C (m + 1 + 11) (m + 1))))
        = K.add (K.mul (castN K 479001600) (castN K (LibBinom.C (m + 12) m)))
            (K.mul (castN K 12) (K.mul (castN K 39916800) (castN K (LibBinom.C (m + 1 + 11) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact13 : ∀ m, K.mul (castN K 6227020800) (castN K (LibBinom.C (m + 13) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10))) (K.add (castN K m) (castN K 11))) (K.add (castN K m) (castN K 12))) (K.add (castN K m) (castN K 13)))
  | 0 => by
    rw [show LibBinom.C (0 + 13) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 13) (m + 1) = LibBinom.C (m + 13) m + LibBinom.C (m + 1 + 12) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 13) m) (LibBinom.C (m + 1 + 12) (m + 1))]
    have ih := fact13 m
    have hp := fact12 K (m + 1)
    rw [show K.mul (castN K 6227020800) (K.add (castN K (LibBinom.C (m + 13) m)) (castN K (LibBinom.C (m + 1 + 12) (m + 1))))
        = K.add (K.mul (castN K 6227020800) (castN K (LibBinom.C (m + 13) m)))
            (K.mul (castN K 13) (K.mul (castN K 479001600) (castN K (LibBinom.C (m + 1 + 12) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

theorem fact14 : ∀ m, K.mul (castN K 87178291200) (castN K (LibBinom.C (m + 14) m)) = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (castN K m) (castN K 1)) (K.add (castN K m) (castN K 2))) (K.add (castN K m) (castN K 3))) (K.add (castN K m) (castN K 4))) (K.add (castN K m) (castN K 5))) (K.add (castN K m) (castN K 6))) (K.add (castN K m) (castN K 7))) (K.add (castN K m) (castN K 8))) (K.add (castN K m) (castN K 9))) (K.add (castN K m) (castN K 10))) (K.add (castN K m) (castN K 11))) (K.add (castN K m) (castN K 12))) (K.add (castN K m) (castN K 13))) (K.add (castN K m) (castN K 14)))
  | 0 => by
    rw [show LibBinom.C (0 + 14) 0 = 1 from LibBinom.C_zero_right _]
    lib_ringz
  | m + 1 => by
    have e : LibBinom.C (m + 1 + 14) (m + 1) = LibBinom.C (m + 14) m + LibBinom.C (m + 1 + 13) (m + 1) := rfl
    rw [e, LibBinom.castN_add K (LibBinom.C (m + 14) m) (LibBinom.C (m + 1 + 13) (m + 1))]
    have ih := fact14 m
    have hp := fact13 K (m + 1)
    rw [show K.mul (castN K 87178291200) (K.add (castN K (LibBinom.C (m + 14) m)) (castN K (LibBinom.C (m + 1 + 13) (m + 1))))
        = K.add (K.mul (castN K 87178291200) (castN K (LibBinom.C (m + 14) m)))
            (K.mul (castN K 14) (K.mul (castN K 6227020800) (castN K (LibBinom.C (m + 1 + 13) (m + 1))))) by lib_ringz, ih, hp,
      show castN K (m + 1) = K.add K.one (castN K m) from rfl]
    lib_ringz

end LibSelfConvAllFact

#print axioms LibSelfConvAllFact.fact0
#print axioms LibSelfConvAllFact.fact1
#print axioms LibSelfConvAllFact.fact2
#print axioms LibSelfConvAllFact.fact3
#print axioms LibSelfConvAllFact.fact4
#print axioms LibSelfConvAllFact.fact5
#print axioms LibSelfConvAllFact.fact6
#print axioms LibSelfConvAllFact.fact7
#print axioms LibSelfConvAllFact.fact8
#print axioms LibSelfConvAllFact.fact9
#print axioms LibSelfConvAllFact.fact10
#print axioms LibSelfConvAllFact.fact11
#print axioms LibSelfConvAllFact.fact12
#print axioms LibSelfConvAllFact.fact13
#print axioms LibSelfConvAllFact.fact14

#print axioms LibSelfConvAllFact.C_self
