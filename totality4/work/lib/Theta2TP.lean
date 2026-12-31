/-
  lib/Theta2TP.lean — T46 shared library (G938–G939): truncated version of the θ₂ product formula (coefficient form).

  R[q]/(q^{2r₀+2}) with q = X, N = K₀ + r₀, 2r₀+1 < K₀(K₀+1):
    corr2_fixed    j ≤ K₀, d + j ≤ 2r₀+1 ⇒ [q^d] (q²;q²)_{2N}·corr2_{N,j} = [q^d] q^{2tri j}
    corr2_high     2r₀+1 < 2tri j ⇒ corr2_{N,j} = 0
    theta2_tp      d + K₀ ≤ 2r₀+1 ⇒ [q^d] (q²;q²)_{2N}·Π_{n<N}(1+q^{2n+2})(1+q^{2n})
                                  = [q^d] (Σ_{k≤K₀} q^{k²+k} + Σ_{k<K₀} q^{2tri(k+1)})      (= 2Σ_{k≥0} q^{k(k+1)})
  i.e. (q²;q²)_∞ Π_{n≥1}(1+q^{2n})(1+q^{2n−2}) = Σ_{k∈ℤ} q^{k(k+1)} (θ₂ form; with q = Q⁴, Σ_{d odd} Q^{d²} = Q·Σ Q^{4k(k+1)} — agent3 G44d).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2Prod
import lib.JTPThetaTP
import lib.TPShift
import lib.NatLe

namespace LibTheta2TP
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibMacMahon LibJTPTrunc LibJTPSum LibJTPThetaTP LibTheta2Prod
  LibTPoly LibTPChar LibTPShift LibQPoch

variable {R : Type} (K : CRing R) (r0 : Nat)

theorem corr2_fixed (K0 j : Nat) (hj : j ≤ K0) (d : Nat) (hd : d + j ≤ r0 + r0 + 1) :
    coeff K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
        (corr2 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) j)) d
      = coeff K (r0 + r0 + 1) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (tri j + tri j)) d := by
  have h := jtp_fixed K K0 r0 j hj
  rw [← corr2_shift] at h
  apply cancel_Xpow K (r0 + r0 + 1) _ _ j _ d hd
  rw [← pw_add' (tpR K (r0 + r0 + 1)), show tri j + tri j + j = j * j from tri_sq j, ← h]
  generalize qp _ _ _ = P
  generalize corr2 _ _ _ _ = Q
  lib_ring

theorem corr2_high (N j : Nat) (hj : r0 + r0 + 1 < tri j + tri j) : corr2 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) N j = (tpR K (r0 + r0 + 1)).zero := by
  unfold corr2
  rw [sum_ext (toSemi (tpR K (r0 + r0 + 1))) _ (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun a => by
    rw [LibQPoch.X_pow_high K (r0 + r0 + 1) _ (Nat.lt_of_lt_of_le hj (by
      have h1 : tri j ≤ tri (a + j) := by
        rw [Nat.add_comm a j, tri_add j a]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact Nat.le_trans (Nat.add_le_add h1 h1) (Nat.le_add_left _ _)))]
    lib_ring)]
  exact sum_zero (toSemi (tpR K (r0 + r0 + 1))) _

theorem tri_mono (K0 j : Nat) (h : K0 + 1 ≤ j) : tri K0 + tri K0 + (K0 + K0) ≤ tri j + tri j := by
  obtain ⟨e, he⟩ := exists_add h
  rw [he, tri_add (K0 + 1) e]
  show tri K0 + tri K0 + (K0 + K0) ≤ tri K0 + K0 + tri e + (K0 + 1) * e + (tri K0 + K0 + tri e + (K0 + 1) * e)
  lib_nat_le

/-- **Truncated θ₂ product formula (coefficient form).** -/
theorem theta2_tp (K0 : Nat) (hK2 : r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0)) (d : Nat) (hd : d + K0 ≤ r0 + r0 + 1) :
    coeff K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
        ((tpR K (r0 + r0 + 1)).mul (prodF (tpR K (r0 + r0 + 1)) (fun n => (tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 2))) (K0 + r0))
          (prodF (tpR K (r0 + r0 + 1)) (fun n => (tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n))) (K0 + r0)))) d
      = coeff K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).add (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k + k)) (rng (K0 + 1)))
          (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (tri (k + 1) + tri (k + 1))) (rng K0))) d := by
  have hdM : d ≤ r0 + r0 + 1 := Nat.le_trans (Nat.le_add_right d K0) hd
  rw [prod_theta2, (tpR K (r0 + r0 + 1)).distrib, coeff_add K _ _ _ d hdM, coeff_add K _ _ _ d hdM]
  -- first sum: ring identity
  have hk1 : ∀ k, K0 + 1 ≤ k → corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k = (tpR K (r0 + r0 + 1)).zero := by
    intro k hk
    apply corr_high K r0
    have h2 := tri_mono K0 k hk
    have h3 : tri k + tri k + k = k * k := tri_sq k
    calc r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0) := hK2
      _ ≤ tri k + tri k := h2
      _ ≤ k * k := by rw [← h3]; exact Nat.le_add_right _ _
  have p1 : (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0))) (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) k) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)) (rng (K0 + r0 + 1)))
      = sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k + k)) (rng (K0 + 1)) := by
    refine (mul_sum (toSemi (tpR K (r0 + r0 + 1))) _ _ _).trans ?_
    rw [show K0 + r0 + 1 = (K0 + 1) + r0 by lib_nat, sum_rng_add]
    rw [sum_ext (toSemi (tpR K (r0 + r0 + 1))) (fun j => (toSemi (tpR K (r0 + r0 + 1))).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0))) ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + 1 + j)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + 1 + j))))
      (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun j => by show (tpR K (r0 + r0 + 1)).mul _ _ = _; rw [hk1 _ (Nat.le_add_right _ _)]; lib_ring)]
    rw [show sum (toSemi (tpR K (r0 + r0 + 1))) (fun _ => (tpR K (r0 + r0 + 1)).zero) (rng r0) = (tpR K (r0 + r0 + 1)).zero from sum_zero (toSemi (tpR K (r0 + r0 + 1))) _]
    refine ((toSemi (tpR K (r0 + r0 + 1))).add_comm _ _ |>.trans ((toSemi (tpR K (r0 + r0 + 1))).zero_add _)).trans ?_
    refine sum_ext_mem (toSemi (tpR K (r0 + r0 + 1))) _ _ _ (fun k hk => ?_)
    have h := jtp_fixed K K0 r0 k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))
    show (tpR K (r0 + r0 + 1)).mul _ ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) k) _) = _
    rw [pw_add' (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k) k, ← h]
    generalize qp _ _ _ = P
    generalize corr _ _ _ _ = Qc
    lib_ring
  rw [p1]
  refine congrArg (K.add _) ?_
  -- second sum: coefficientwise
  have hm : (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0))) (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => corr2 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (k + 1)) (rng (K0 + r0 + 1)))
      = sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0))) (corr2 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (k + 1))) (rng (K0 + r0 + 1)) :=
    mul_sum (toSemi (tpR K (r0 + r0 + 1))) _ _ _
  rw [hm]
  rw [coeff_sum K (r0 + r0 + 1) _ d hdM, coeff_sum K (r0 + r0 + 1) _ d hdM]
  rw [show K0 + r0 + 1 = K0 + (r0 + 1) by lib_nat, sum_rng_add (toSemi K)]
  have hz : sum (toSemi K) (fun j => coeff K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0))) (corr2 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + j + 1))) d) (rng (r0 + 1)) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      show coeff K _ ((tpR K (r0 + r0 + 1)).mul _ (corr2 (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + j + 1))) d = K.zero
      rw [corr2_high K r0 _ (K0 + j + 1) (Nat.lt_of_lt_of_le hK2 (tri_mono K0 (K0 + j + 1) (by
        show K0 + 1 ≤ K0 + j + 1; exact Nat.succ_le_succ (Nat.le_add_right K0 j))))]
      rw [show (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0))) (tpR K (r0 + r0 + 1)).zero = (tpR K (r0 + r0 + 1)).zero by lib_ring]
      exact coeff_zero K _ d hdM)]
    exact sum_zero (toSemi K) _
  rw [hz]
  show K.add _ K.zero = _
  rw [show ∀ z : R, K.add z K.zero = z from fun z => by lib_ring]
  refine sum_ext_mem (toSemi K) _ _ _ (fun k hk => ?_)
  exact corr2_fixed K r0 K0 (k + 1) (LibBinom.mem_rng hk) d (Nat.le_trans (Nat.add_le_add_left (LibBinom.mem_rng hk) d) hd)

end LibTheta2TP

#print axioms LibTheta2TP.corr2_fixed
#print axioms LibTheta2TP.corr2_high
#print axioms LibTheta2TP.theta2_tp

#print axioms LibTheta2TP.tri_mono
