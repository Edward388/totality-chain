/-
  ym/ExpRat — T45C-g1 step 35 (Wilson weight, part 3): the coefficients c_k = 1/k! on Q satisfy the hypotheses of
  ym/ExpProdE: c_0 = 1, c_k ≥ 0 (in the order ratO) and the exponential law
      c_n (u + w)^n = Σ_{i+j=n} c_i u^i c_j w^j,
  from the exponential binomial theorem of the shared library (lib ExpBinom.et_binom, x^k/k! = LibExpCauchy.et).
    cfQ          c_k = et 1 k = 1/k!
    et_eq        et x k = c_k x^k
    conv_eq      ExpProdE.conv = LibConvAnti.conv
    cfQ_nn       c_k ≥ 0
    lawQ         the exponential law for c
    cfQ_fact     c_k = (k!)⁻¹ in the form of stmt/clay/WilsonG.ZNG (invQ (qN (factN k)))
    coef_eq      β^k/k! (qdiv (qpow β k) (qN (factN k))) = c_k β^k
  Lean 4 core only, no axioms.
-/
import ym.ExpProdE
import lib.ExpBinom
import stmt.clay.RatORing
import stmt.clay.AltFact

namespace ExpRat

open LibRat LibRing DetChain LinkIntegral Open.YangMillsC.RatORing

theorem one_ne : ratR.one ≠ ratR.zero := fun e => Nat.noConfusion (Int.ofNat.inj (num_eq_zero_of _ e))

/-- c_k = 1/k! -/
def cfQ (k : Nat) : Q := LibExpCauchy.et ratR ratPos ratOF ratR.one k

theorem et_eq (x : Q) : ∀ k, LibExpCauchy.et ratR ratPos ratOF x k = ratR.mul (cfQ k) (pwR ratR x k)
  | 0 => by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
  | k + 1 => by
    show ratR.mul (ratR.mul (LibExpCauchy.et ratR ratPos ratOF x k) x) (ratOF.inv (castN ratR (k + 1)))
      = ratR.mul (ratR.mul (ratR.mul (cfQ k) ratR.one) (ratOF.inv (castN ratR (k + 1)))) (ratR.mul (pwR ratR x k) x)
    rw [et_eq x k]
    generalize cfQ k = c; generalize pwR ratR x k = p; generalize ratOF.inv (castN ratR (k + 1)) = i
    lib_ring

theorem conv_eq : ∀ n (a b : Nat → Q), ExpProdE.conv ratR a b n = LibConvAnti.conv ratR a b n
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show ratR.add (ratR.mul (a 0) (b (n + 1))) (ExpProdE.conv ratR (fun i => a (i + 1)) b n)
      = ratR.add (ratR.mul (a 0) (b (n + 1))) (LibConvAnti.conv ratR (fun i => a (i + 1)) b n)
    rw [conv_eq n (fun i => a (i + 1)) b]

theorem cfQ_nn : ∀ k, ratO.le ratR.zero (cfQ k)
  | 0 => one_nn
  | k + 1 => by
    have h := cfQ_nn k
    have h' : ratPos.nn (cfQ k) := nn_of_eq (by unfold sub; lib_ring) h
    have hc := LibExpCauchy.cast_succ_pos ratR ratPos ratOF one_ne k
    have hi : ratPos.nn (ratOF.inv (castN ratR (k + 1))) := LibOF.nn_inv ratR ratPos ratOF _ hc.1 hc.2
    have m : ratPos.nn (ratR.mul (ratR.mul (cfQ k) ratR.one) (ratOF.inv (castN ratR (k + 1)))) :=
      ratPos.nn_mul _ _ (ratPos.nn_mul _ _ h' (LibOF.nn_one ratR ratPos)) hi
    show ratPos.nn (sub ratR (ratR.mul (ratR.mul (cfQ k) ratR.one) (ratOF.inv (castN ratR (k + 1)))) ratR.zero)
    exact nn_of_eq (by unfold sub; lib_ring) m

/-- **the exponential law for c_k = 1/k!** -/
theorem lawQ (u w : Q) (n : Nat) : ratR.mul (cfQ n) (pwR ratR (ratR.add u w) n)
    = ExpProdE.conv ratR (fun i => ratR.mul (cfQ i) (pwR ratR u i)) (fun j => ratR.mul (cfQ j) (pwR ratR w j)) n := by
  rw [← et_eq, LibExpBinom.et_binom ratR ratPos ratOF one_ne u w n, conv_eq,
    LibConvAssoc.conv_ext_l ratR _ _ _ (fun i => et_eq u i) n,
    LibConvProd.conv_ext_r ratR _ _ _ (fun j => et_eq w j) n]

theorem castN_qN : ∀ n, castN ratR n = Open.YangMills.qN n
  | 0 => rfl
  | n + 1 => by
    show ratR.add ratR.one (castN ratR n) = _
    rw [castN_qN n, Open.YangMillsC.AltFact.qN_succ]
    generalize Open.YangMills.qN n = q; lib_ring

/-- **c_k = (k!)⁻¹** -/
theorem cfQ_fact : ∀ k, cfQ k = invQ (Open.YangMills.qN (Open.YangMills.factN k))
  | 0 => rfl
  | k + 1 => by
    show ratR.mul (ratR.mul (cfQ k) ratR.one) (invQ (castN ratR (k + 1))) = Open.YangMillsC.AltFact.vF (k + 1)
    rw [Open.YangMillsC.AltFact.vF_succ, castN_qN (k + 1), cfQ_fact k]
    show _ = ratR.mul (invQ (Open.YangMills.qN (k + 1))) (invQ (Open.YangMills.qN (Open.YangMills.factN k)))
    generalize invQ (Open.YangMills.qN (k + 1)) = a; generalize invQ (Open.YangMills.qN (Open.YangMills.factN k)) = b
    lib_ring

theorem qpow_pw (β : Q) : ∀ k, Open.YangMills.qpow β k = pwR ratR β k
  | 0 => rfl
  | k + 1 => by
    show ratR.mul (Open.YangMills.qpow β k) β = ratR.mul (pwR ratR β k) β
    rw [qpow_pw β k]

/-- **β^k/k! = c_k β^k** -/
theorem coef_eq (β : Q) (k : Nat) :
    Open.YangMills.qdiv (Open.YangMills.qpow β k) (Open.YangMills.qN (Open.YangMills.factN k)) = ratR.mul (cfQ k) (pwR ratR β k) := by
  show ratR.mul (Open.YangMills.qpow β k) (invQ (Open.YangMills.qN (Open.YangMills.factN k))) = _
  rw [qpow_pw, ← cfQ_fact]
  generalize cfQ k = c; generalize pwR ratR β k = p
  lib_ring

end ExpRat

#print axioms ExpRat.et_eq
#print axioms ExpRat.conv_eq
#print axioms ExpRat.cfQ_nn
#print axioms ExpRat.lawQ
#print axioms ExpRat.castN_qN
#print axioms ExpRat.cfQ_fact
#print axioms ExpRat.coef_eq
