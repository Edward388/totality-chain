/-
  lib/JTPSum.lean — T46 shared library (G921–G923): truncated Jacobi triple product at a single truncation degree for all k ≤ K₀, in weighted-sum form.

    qp_tail        if x^{n} = 0 (n > m) then (x;x)_{m+t} = (x;x)_m
    trunc_neg, trunc_qp   truncation map with sign and q-Pochhammer
    jtp_fixed      N = K₀ + r₀, k ≤ K₀: in R[q]/(q^{2r₀+2}), (q²;q²)_{2N}·corr_{N,k} = q^{k²}
    jtp_weighted   Σ_{k≤K₀} w_k q^{k²} = (q²;q²)_{2N}·Σ_{k≤K₀} w_k corr_{N,k}      (w_k: any coefficients, e.g. (±1)^k, (±1)^k k²)
  agent3 request (z = ±1, step before the logarithmic derivative). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPTrunc

namespace LibJTPSum
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibMacMahon LibQPoch LibTPTrunc LibJTPTrunc

variable {R : Type} (K : CRing R)

/-- **q-Pochhammer tail.** -/
theorem qp_tail {S : Type} (T : CRing S) (x : S) (m : Nat) (hnil : ∀ n, m < n → pw T x n = T.zero) :
    ∀ t, qp T x (m + t) = qp T x m
  | 0 => rfl
  | t + 1 => by
    show T.mul (qp T x (m + t)) (sub T T.one (pw T x (m + t + 1))) = qp T x m
    rw [qp_tail T x m hnil t, hnil (m + t + 1) (Nat.lt_succ_of_le (Nat.le_add_right m t))]
    unfold sub; lib_ring

variable (M M' : Nat) (hM : M' ≤ M)

include hM in
theorem trunc_neg (A : TP R M) : trunc K M M' ((tpR K M).neg A) = (tpR K M').neg (trunc K M M' A) :=
  build_ext M' _ _ (fun k hk => by
    show coeff K M ((tpR K M).neg A) k = K.neg (coeff K M' (build M' (coeff K M A)) k)
    rw [coeff_build K M' _ k hk]
    exact coeff_build K M _ k (Nat.le_trans hk hM))

include hM in
theorem trunc_qp (x : TP R M) : ∀ m, trunc K M M' (qp (tpR K M) x m) = qp (tpR K M') (trunc K M M' x) m
  | 0 => trunc_one K M M' hM
  | m + 1 => by
    show trunc K M M' ((tpR K M).mul (qp (tpR K M) x m) ((tpR K M).add (tpR K M).one ((tpR K M).neg (pw (tpR K M) x (m + 1)))))
      = (tpR K M').mul (qp (tpR K M') (trunc K M M' x) m)
          ((tpR K M').add (tpR K M').one ((tpR K M').neg (pw (tpR K M') (trunc K M M' x) (m + 1))))
    rw [trunc_mul K M M' hM, trunc_add K M M' hM, trunc_one K M M' hM, trunc_neg K M M' hM, trunc_pw K M M' hM, trunc_qp x m]

/-- **At a single truncation degree.** N = K₀ + r₀, k ≤ K₀. -/
theorem jtp_fixed (K0 r0 k : Nat) (hk : k ≤ K0) :
    (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
      (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)
    = pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k) := by
  obtain ⟨s, hs⟩ := exists_add hk
  have hN : K0 + r0 = k + (s + r0) := by rw [hs]; lib_nat
  rw [hN]
  have hle : r0 + r0 + 1 ≤ (s + r0) + (s + r0) + 1 :=
    Nat.succ_le_succ (Nat.add_le_add (Nat.le_add_left r0 s) (Nat.le_add_left r0 s))
  have h1 := congrArg (trunc K ((s + r0) + (s + r0) + 1) (r0 + r0 + 1)) (jtp_trunc K k (s + r0))
  rw [trunc_mul K _ _ hle, trunc_qp K _ _ hle, trunc_mul K _ _ hle, trunc_X K _ _ hle, trunc_corr K _ _ hle,
    trunc_pw K _ _ hle, trunc_X K _ _ hle] at h1
  -- matching q-Pochhammer lengths: both (x;x)_{r0}
  have hnil := nil_sq K r0
  have t1 : qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (k + (s + r0) + k)
      = qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) r0 := by
    rw [show k + (s + r0) + k = r0 + (k + s + k) by lib_nat]
    exact qp_tail _ _ r0 hnil _
  have t2 : qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (k + (s + r0) + (k + (s + r0)))
      = qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) r0 := by
    rw [show k + (s + r0) + (k + (s + r0)) = r0 + (k + s + k + s + r0) by lib_nat]
    exact qp_tail _ _ r0 hnil _
  rw [t1] at h1
  show (tpR K (r0 + r0 + 1)).mul (qp _ _ (k + (s + r0) + (k + (s + r0)))) _ = _
  rw [t2]
  exact h1

/-- **Weighted sum.** -/
theorem jtp_weighted (K0 r0 : Nat) (w : Nat → TP R (r0 + r0 + 1)) :
    sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (w k) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k))) (rng (K0 + 1))
    = (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
        (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (w k) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)) (rng (K0 + 1))) := by
  refine Eq.trans ?_ (mul_sum (toSemi (tpR K (r0 + r0 + 1))) _ _ _).symm
  refine sum_ext_mem (toSemi (tpR K (r0 + r0 + 1))) _ _ _ (fun k hk => ?_)
  have h := jtp_fixed K K0 r0 k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))
  show _ = (tpR K (r0 + r0 + 1)).mul _ ((tpR K (r0 + r0 + 1)).mul (w k) _)
  rw [← h]
  generalize qp _ _ _ = P
  generalize corr _ _ _ _ = Q
  lib_ring

end LibJTPSum

#print axioms LibJTPSum.qp_tail
#print axioms LibJTPSum.trunc_qp
#print axioms LibJTPSum.jtp_fixed
#print axioms LibJTPSum.jtp_weighted

#print axioms LibJTPSum.trunc_neg
