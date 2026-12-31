/-
  lib/JTPThetaTP.lean — T46 shared library (G924c): product formula for theta θ(c) = Σ_{k∈ℤ} cᵏ q^{k²}, truncated version (c² = 1, e.g. c = ±1).

  In R[q]/(q^{2r₀+2}) with q = X, N = K₀ + r₀, if (K₀+1)² > 2r₀+1 then
    corr_high   if k² > 2r₀+1 then corr_{N,k} = 0
    theta_c     (q²;q²)_{2N}·Π_{n<N}(1 + q^{2n+1}c)² = Σ_{k≤K₀} cᵏ q^{k²} + Σ_{k<K₀} c^{k+1} q^{(k+1)²}     (= 1 + 2Σ_{k=1}^{K₀} cᵏ q^{k²})
  I.e. (q²;q²)_∞ Π_{n≥1}(1 + c q^{2n−1})² = Σ_{k∈ℤ} cᵏ q^{k²} holds in degrees below q^{2r₀+2} (θ(±1) of agent3 request (2)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPTheta

namespace LibJTPThetaTP
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibMacMahon LibQPoch LibTPTrunc LibJTPTrunc LibJTPSum LibJTPTheta

variable {R : Type} (K : CRing R) (r0 : Nat)

theorem sq_le_add (b k : Nat) : k * k ≤ (b + k) * (b + k) + b * b :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_add_left k b) (Nat.le_add_left k b)) (Nat.le_add_right _ _)

/-- **corr vanishes for large k.** -/
theorem corr_high (N k : Nat) (hk : r0 + r0 + 1 < k * k) : corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) N k = (tpR K (r0 + r0 + 1)).zero := by
  unfold corr
  rw [sum_ext (toSemi (tpR K (r0 + r0 + 1))) _ (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun b => by
    rw [X_pow_high K (r0 + r0 + 1) _ (Nat.lt_of_lt_of_le hk (sq_le_add b k))]; lib_ring)]
  exact sum_zero (toSemi (tpR K (r0 + r0 + 1))) _

theorem sq_mono (K0 j : Nat) : (K0 + 1) * (K0 + 1) ≤ (K0 + 1 + j) * (K0 + 1 + j) :=
  Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- **Product formula for theta θ(c) (truncated version).** -/
theorem theta_c (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) (c : TP R (r0 + r0 + 1))
    (hc : (tpR K (r0 + r0 + 1)).mul c c = (tpR K (r0 + r0 + 1)).one) :
    (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
      (prodF (tpR K (r0 + r0 + 1)) (fun n => (tpR K (r0 + r0 + 1)).mul
        ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) c))
        ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) c))) (K0 + r0))
    = (tpR K (r0 + r0 + 1)).add
        (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c k) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c (k + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((k + 1) * (k + 1)))) (rng K0)) := by
  rw [prod_c (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) c hc (K0 + r0)]
  have hz : ∀ j, corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + 1 + j) = (tpR K (r0 + r0 + 1)).zero :=
    fun j => corr_high K r0 _ _ (Nat.lt_of_lt_of_le hK (sq_mono K0 j))
  -- first sum: k < K₀+1 and the rest (0)
  have e1 : sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c k) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)) (rng (K0 + r0 + 1))
      = sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c k) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)) (rng (K0 + 1)) := by
    rw [show K0 + r0 + 1 = (K0 + 1) + r0 by lib_nat, sum_rng_add]
    rw [sum_ext (toSemi (tpR K (r0 + r0 + 1)))
      (fun j => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c (K0 + 1 + j)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + 1 + j)))
      (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun j => by rw [hz]; lib_ring)]
    exact (congrArg ((toSemi (tpR K (r0 + r0 + 1))).add _) (sum_zero (toSemi (tpR K (r0 + r0 + 1))) _)).trans (((tpR K (r0 + r0 + 1)).add_comm _ _).trans ((tpR K (r0 + r0 + 1)).zero_add _))
  -- second sum: k < K₀ and the rest (0)
  have e2 : sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c (k + 1)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (k + 1))) (rng (K0 + r0 + 1))
      = sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c (k + 1)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (k + 1))) (rng K0) := by
    rw [show K0 + r0 + 1 = K0 + (r0 + 1) by lib_nat, sum_rng_add]
    rw [sum_ext (toSemi (tpR K (r0 + r0 + 1)))
      (fun j => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) c (K0 + j + 1)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + j + 1)))
      (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun j => by
      rw [show K0 + j + 1 = K0 + 1 + j by lib_nat, hz]; lib_ring)]
    exact (congrArg ((toSemi (tpR K (r0 + r0 + 1))).add _) (sum_zero (toSemi (tpR K (r0 + r0 + 1))) _)).trans (((tpR K (r0 + r0 + 1)).add_comm _ _).trans ((tpR K (r0 + r0 + 1)).zero_add _))
  rw [e1, e2, (tpR K (r0 + r0 + 1)).distrib]
  refine congrArg (fun z => (tpR K (r0 + r0 + 1)).add z _) (jtp_weighted K K0 r0 (fun k => pw (tpR K (r0 + r0 + 1)) c k)).symm |>.trans ?_
  refine congrArg ((tpR K (r0 + r0 + 1)).add _) ?_
  refine Eq.trans (mul_sum (toSemi (tpR K (r0 + r0 + 1))) _ _ _) ?_
  refine sum_ext_mem (toSemi (tpR K (r0 + r0 + 1))) _ _ _ (fun k hk => ?_)
  have h := jtp_fixed K K0 r0 (k + 1) (LibBinom.mem_rng hk)
  rw [← h]
  show (tpR K (r0 + r0 + 1)).mul _ ((tpR K (r0 + r0 + 1)).mul _ _) = _
  generalize qp _ _ _ = P
  generalize corr _ _ _ _ = Q
  lib_ring

end LibJTPThetaTP

#print axioms LibJTPThetaTP.corr_high
#print axioms LibJTPThetaTP.theta_c

#print axioms LibJTPThetaTP.sq_le_add
#print axioms LibJTPThetaTP.sq_mono
