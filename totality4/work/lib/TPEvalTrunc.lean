/-
  lib/TPEvalTrunc.lean — T46 shared library (G948): evaluation commutes with truncation.

    trunc_iota     trunc (ι c) = ι c
    trunc_ev       if M″ ≤ M′ then trunc_{M′→M″} (ev_Y A) = ev_{trunc Y} A
  (For moving substitution versions to a smaller truncated ring.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPEval
import lib.TPTrunc

namespace LibTPEvalTrunc
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibTPEval LibTPTrunc LibCvAlg

variable {R : Type} (K : CRing R) (M' M'' : Nat) (hM : M'' ≤ M')

include hM in
theorem trunc_iota (c : R) : trunc K M' M'' (iota K M' c) = iota K M'' c :=
  build_ext M'' _ _ (fun k hk => coeff_build K M' _ k (Nat.le_trans hk hM))

include hM in
theorem trunc_ev (M : Nat) (Y : TP R M') (A : TP R M) :
    trunc K M' M'' (ev K M M' Y A) = ev K M M'' (trunc K M' M'' Y) A := by
  unfold ev
  rw [trunc_sum K M' M'' hM]
  refine sum_ext (toSemi (tpR K M'')) _ _ (fun d => ?_) _
  rw [trunc_mul K M' M'' hM, trunc_iota K M' M'' hM, trunc_pw K M' M'' hM]

end LibTPEvalTrunc

#print axioms LibTPEvalTrunc.trunc_iota
#print axioms LibTPEvalTrunc.trunc_ev
