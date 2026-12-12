/-
  lib/Theta2Ring.lean — T46 shared library (G940a): the θ₂ product formula as a ring identity in a small truncated ring.

    trunc_prodF    truncation map and finite products
    theta2_ring    if R′ + K₀ ≤ 2r₀+1, 2r₀+1 < K₀(K₀+1), N = K₀ + r₀, then in R[q]/(q^{R′+1})
                   (q²;q²)_{2N}·Π_{n<N}(1+q^{2n+2})(1+q^{2n}) = Σ_{k≤K₀} q^{k²+k} + Σ_{k<K₀} q^{2tri(k+1)}
  (A form to which the substitution q ↦ Q⁴ (TPEval) can be applied.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2TP
import lib.TPTrunc

namespace LibTheta2Ring
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPTrunc LibJTPSum LibTheta2TP

variable {R : Type} (K : CRing R)

theorem trunc_prodF (M M' : Nat) (hM : M' ≤ M) (f : Nat → TP R M) : ∀ n,
    trunc K M M' (prodF (tpR K M) f n) = prodF (tpR K M') (fun i => trunc K M M' (f i)) n
  | 0 => trunc_one K M M' hM
  | n + 1 => by
    show trunc K M M' ((tpR K M).mul (prodF (tpR K M) f n) (f n)) = (tpR K M').mul _ _
    rw [trunc_mul K M M' hM, trunc_prodF M M' hM f n]

/-- **θ₂ product formula (ring identity).** -/
theorem theta2_ring (r0 K0 R' : Nat) (hK2 : r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0)) (hR : R' + K0 ≤ r0 + r0 + 1) :
    (tpR K R').mul (qp (tpR K R') ((tpR K R').mul (X K R') (X K R')) ((K0 + r0) + (K0 + r0)))
        ((tpR K R').mul (prodF (tpR K R') (fun n => (tpR K R').add (tpR K R').one (pw (tpR K R') (X K R') (n + n + 2))) (K0 + r0))
          (prodF (tpR K R') (fun n => (tpR K R').add (tpR K R').one (pw (tpR K R') (X K R') (n + n))) (K0 + r0)))
      = (tpR K R').add (sum (toSemi (tpR K R')) (fun k => pw (tpR K R') (X K R') (k * k + k)) (rng (K0 + 1)))
          (sum (toSemi (tpR K R')) (fun k => pw (tpR K R') (X K R') (tri (k + 1) + tri (k + 1))) (rng K0)) := by
  have hM : R' ≤ r0 + r0 + 1 := Nat.le_trans (Nat.le_add_right R' K0) hR
  have h := trunc_eq_of_coeff K (r0 + r0 + 1) R' _ _ (fun d hd => theta2_tp K r0 K0 hK2 d (Nat.le_trans (Nat.add_le_add_right hd K0) hR))
  rw [trunc_mul K _ _ hM, trunc_mul K _ _ hM, trunc_qp K _ _ hM, trunc_mul K _ _ hM, trunc_X K _ _ hM,
    trunc_prodF K _ _ hM, trunc_prodF K _ _ hM, trunc_add K _ _ hM, trunc_sum K _ _ hM, trunc_sum K _ _ hM] at h
  have f1 : ∀ n, trunc K (r0 + r0 + 1) R' ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 2)))
      = (tpR K R').add (tpR K R').one (pw (tpR K R') (X K R') (n + n + 2)) := by
    intro n; rw [trunc_add K _ _ hM, trunc_one K _ _ hM, trunc_pw K _ _ hM, trunc_X K _ _ hM]
  have f2 : ∀ n, trunc K (r0 + r0 + 1) R' ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n)))
      = (tpR K R').add (tpR K R').one (pw (tpR K R') (X K R') (n + n)) := by
    intro n; rw [trunc_add K _ _ hM, trunc_one K _ _ hM, trunc_pw K _ _ hM, trunc_X K _ _ hM]
  have g1 : ∀ k, trunc K (r0 + r0 + 1) R' (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k + k)) = pw (tpR K R') (X K R') (k * k + k) := by
    intro k; rw [trunc_pw K _ _ hM, trunc_X K _ _ hM]
  have g2 : ∀ k, trunc K (r0 + r0 + 1) R' (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (tri (k + 1) + tri (k + 1))) = pw (tpR K R') (X K R') (tri (k + 1) + tri (k + 1)) := by
    intro k; rw [trunc_pw K _ _ hM, trunc_X K _ _ hM]
  rw [prodF_ext (tpR K R') _ _ f1, prodF_ext (tpR K R') _ _ f2, sum_ext (toSemi (tpR K R')) _ _ g1, sum_ext (toSemi (tpR K R')) _ _ g2] at h
  exact h

end LibTheta2Ring

#print axioms LibTheta2Ring.trunc_prodF
#print axioms LibTheta2Ring.theta2_ring
