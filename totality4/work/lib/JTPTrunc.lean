/-
  lib/JTPTrunc.lean — T46 shared library (G920c): truncated Jacobi triple product (z^k coefficient), agent3 request.

  in R[q]/(q^{2r+2}) with N = k + r, q = X:
    jtp_trunc     (q²;q²)_{N+k} · Σ_{b≤N} q^{(b+k)²+b²}[N; b+k]_{q²}[N; b]_{q²} = q^{k²}
  The left sum is the z^k coefficient of Π_{n≤N}(1 + q^{2n−1}z)(1 + q^{2n−1}/z) (LibJTPFinite.jtp_two collected with zw = 1), and (q²;q²)_{N+k}
  agrees with (q²;q²)_∞ in degrees below q^{2r+2}. That is, the z^k coefficient of Π_{n≥1}(1 − q^{2n})(1 + q^{2n−1}z)(1 + q^{2n−1}/z) = Σ_k q^{k²} z^k
  is correct in degrees below q^{2(N−k)+2}.
  Chain: MacMahonTP (cancel q^C at large degree M = 2r+1 + C) → TPTrunc (truncate to degree 2r+1) → QPoch (nilpotent form (x;x)_m[m+r; m]_x = 1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MacMahonTP
import lib.TPTrunc

namespace LibJTPTrunc
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibTPShift LibMacMahon LibMacMahonTP LibQPoch LibTPTrunc

variable {R : Type} (K : CRing R)

/-- Sum of z^k coefficients (any ring, q). -/
def corr {S : Type} (T : CRing S) (q : S) (N k : Nat) : S :=
  sum (toSemi T) (fun b => T.mul (pw T q ((b + k) * (b + k) + b * b))
    (T.mul (gb T (T.mul q q) N (b + k)) (gb T (T.mul q q) N b))) (rng (N + 1))

def rhs {S : Type} (T : CRing S) (q : S) (N k : Nat) : S :=
  T.mul (pw T q (k * k)) (gb T (T.mul q q) (N + N) (N + k))

theorem trunc_corr (M M' : Nat) (hM : M' ≤ M) (N k : Nat) :
    trunc K M M' (corr (tpR K M) (X K M) N k) = corr (tpR K M') (X K M') N k := by
  unfold corr
  rw [trunc_sum K M M' hM]
  refine sum_ext (toSemi (tpR K M')) _ _ (fun b => ?_) _
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_gb K M M' hM,
    trunc_mul K M M' hM, trunc_X K M M' hM]

theorem trunc_rhs (M M' : Nat) (hM : M' ≤ M) (N k : Nat) :
    trunc K M M' (rhs (tpR K M) (X K M) N k) = rhs (tpR K M') (X K M') N k := by
  unfold rhs
  rw [trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_mul K M M' hM, trunc_X K M M' hM]

theorem nil_sq (r : Nat) : ∀ n, r < n → pw (tpR K (r + r + 1)) ((tpR K (r + r + 1)).mul (X K (r + r + 1)) (X K (r + r + 1))) n
    = (tpR K (r + r + 1)).zero := by
  intro n h
  rw [pw_sq (tpR K (r + r + 1))]
  apply X_pow_high K (r + r + 1) (n + n)
  have h' : r + 1 ≤ n := h
  have e : (r + 1) + (r + 1) = (r + r + 1) + 1 := by lib_nat
  have hle : r + r + 1 + 1 ≤ n + n := by rw [← e]; exact Nat.add_le_add h' h'
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle

/-- **Truncated Jacobi triple product (z^k coefficient).** -/
theorem jtp_trunc (k r : Nat) :
    (tpR K (r + r + 1)).mul (qp (tpR K (r + r + 1)) ((tpR K (r + r + 1)).mul (X K (r + r + 1)) (X K (r + r + 1))) (k + r + k))
      (corr (tpR K (r + r + 1)) (X K (r + r + 1)) (k + r) k)
    = pw (tpR K (r + r + 1)) (X K (r + r + 1)) (k * k) := by
  let N := k + r
  let C := tri N + tri N + (N * k + N * k)
  let M := (r + r + 1) + C
  have hM : r + r + 1 ≤ M := Nat.le_add_right _ _
  -- MacMahon at large degree
  have hbig : ∀ d, d ≤ r + r + 1 → coeff K M (corr (tpR K M) (X K M) N k) d = coeff K M (rhs (tpR K M) (X K M) N k) d :=
    fun d hd => macmahon_tp K N k M (Nat.le_add_right k r) d (Nat.add_le_add_right hd C)
  have hsmall : corr (tpR K (r + r + 1)) (X K (r + r + 1)) N k = rhs (tpR K (r + r + 1)) (X K (r + r + 1)) N k := by
    rw [← trunc_corr K M (r + r + 1) hM, ← trunc_rhs K M (r + r + 1) hM]
    exact trunc_eq_of_coeff K M (r + r + 1) _ _ hbig
  show (tpR K (r + r + 1)).mul _ (corr (tpR K (r + r + 1)) (X K (r + r + 1)) N k) = _
  rw [hsmall]
  unfold rhs
  have hq := qp_gb_one_nil (tpR K (r + r + 1)) r ((tpR K (r + r + 1)).mul (X K (r + r + 1)) (X K (r + r + 1))) (nil_sq K r) (k + r + k)
  rw [show N + N = k + r + k + r by lib_nat]
  have swap3 : ∀ a b c : TP R (r + r + 1), (tpR K (r + r + 1)).mul a ((tpR K (r + r + 1)).mul b c)
      = (tpR K (r + r + 1)).mul b ((tpR K (r + r + 1)).mul a c) := by intro a b c; lib_ring
  rw [swap3, hq]
  exact ((tpR K (r + r + 1)).mul_comm _ _).trans ((tpR K (r + r + 1)).one_mul _)

end LibJTPTrunc

#print axioms LibJTPTrunc.trunc_corr
#print axioms LibJTPTrunc.nil_sq
#print axioms LibJTPTrunc.jtp_trunc

#print axioms LibJTPTrunc.trunc_rhs
