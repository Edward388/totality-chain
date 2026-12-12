/-
  lib/TPPosMore.lean — T46 shared library (G947, G949): more positivity in the truncated ring.

    CN_pow_mono   CN(B − A), CN A ⇒ CN(Bᵏ − Aᵏ)           (coefficientwise order is preserved by powers)
    CN_dlt        if P(castN d) for all d, then CN A ⇒ CN(δA)    (the Euler derivation preserves positivity)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPPos
import lib.TPDeriv

namespace LibTPPosMore
open DetChain LibRing LibTPoly LibTPChar LibTPPos LibTPDeriv

variable {R : Type} (K : CRing R) (Q : Pos K) (N : Nat)

theorem CN_pow_mono (A B : TP R N) (hBA : CN K Q N (sub (tpR K N) B A)) (hA : CN K Q N A) :
    ∀ k, CN K Q N (sub (tpR K N) (pw (tpR K N) B k) (pw (tpR K N) A k))
  | 0 => by
    have e : sub (tpR K N) (pw (tpR K N) B 0) (pw (tpR K N) A 0) = (tpR K N).zero := by
      show sub (tpR K N) (tpR K N).one (tpR K N).one = _; unfold sub; lib_ring
    rw [e]; exact CN_zero K Q N
  | k + 1 => by
    have hB : CN K Q N B := by
      have e : B = (tpR K N).add A (sub (tpR K N) B A) := by unfold sub; lib_ring
      rw [e]; exact CN_add K Q N _ _ hA hBA
    have e : sub (tpR K N) (pw (tpR K N) B (k + 1)) (pw (tpR K N) A (k + 1))
        = (tpR K N).add ((tpR K N).mul (sub (tpR K N) (pw (tpR K N) B k) (pw (tpR K N) A k)) B)
            ((tpR K N).mul (pw (tpR K N) A k) (sub (tpR K N) B A)) := by
      show sub (tpR K N) ((tpR K N).mul (pw (tpR K N) B k) B) ((tpR K N).mul (pw (tpR K N) A k) A) = _
      unfold sub; lib_ring
    rw [e]
    exact CN_add K Q N _ _ (CN_mul K Q N _ _ (CN_pow_mono A B hBA hA k) hB) (CN_mul K Q N _ _ (CN_pw K Q N A hA k) hBA)

theorem CN_dlt (hcast : ∀ d, Q.P (castN K d)) (A : TP R N) (hA : CN K Q N A) : CN K Q N (dlt K N A) := by
  intro d hd
  rw [coeff_dlt K N A d hd]
  exact Q.mul _ _ (hcast d) (hA d hd)

end LibTPPosMore

#print axioms LibTPPosMore.CN_pow_mono
#print axioms LibTPPosMore.CN_dlt
