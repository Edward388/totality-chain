/-
  lib/TPEvalDeriv.lean — T46 shared library (G927): Euler derivative and substitution X ↦ Xᵐ.

    dlt_ev_pow     δ(ev_{Xᵐ} A) = m·ev_{Xᵐ}(δA)       (q∂_q and q ↦ qᵐ: e.g. Q∂_Q of θ(Q⁴) = 4·(q∂_q θ)(Q⁴))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPEval
import lib.TPLogDeriv
import lib.Frob
import lib.MacMahon

namespace LibTPEvalDeriv
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQBinom LibQVander LibTPEval LibTPDeriv LibTPLogDeriv LibMacMahon

variable {R : Type} (K : CRing R) (M M' : Nat)

theorem dlt_ev_pow (m : Nat) (A : TP R M) :
    dlt K M' (ev K M M' (pw (tpR K M') (X K M') m) A)
      = (tpR K M').mul (iota K M' (castN K m)) (ev K M M' (pw (tpR K M') (X K M') m) (dlt K M A)) := by
  unfold ev
  rw [dlt_sum]
  refine Eq.trans ?_ (mul_sum (toSemi (tpR K M')) _ _ _).symm
  refine sum_ext_mem (toSemi (tpR K M')) _ _ _ (fun d hd => ?_)
  rw [pw_pw (tpR K M'), dlt_const_mul, dlt_Xpow, coeff_dlt K M A d (Nat.le_of_lt_succ (LibBinom.mem_rng hd)),
    LibFrob.castN_mul K m d, iota_mul, iota_mul]
  show _ = (tpR K M').mul _ _
  lib_ring

end LibTPEvalDeriv

#print axioms LibTPEvalDeriv.dlt_ev_pow
