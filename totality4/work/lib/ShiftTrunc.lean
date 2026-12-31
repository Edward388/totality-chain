/-
  lib/ShiftTrunc.lean — T46 shared library (G1050c): truncated shifted Jacobi triple product (base q, zᵏ coefficient).

  corrS q N k = Σ_{b≤N} q^{tri(b+k)+(b+k)+tri b}[N;b+k]_q[N;b]_q   (the zᵏ coefficient of Π_{n=1}^N(1+zqⁿ)·Π_{n<N}(1+wqⁿ), zw = 1)
    shift_tp        coefficients below degree M − C agree with those of q^{tri(k+1)}[2N;N+k]_q   (cancel q^C, C = tri N + Nk)
    jtp_shift       in R[q]/(q^{r+1}) with N = k + r:  (q;q)_{N+k} · corrS q N k = q^{tri(k+1)}
  I.e. the zᵏ coefficient of Π_{n≥1}(1 − qⁿ)(1 + zqⁿ)(1 + z⁻¹qⁿ⁻¹) = Σ_k q^{k(k+1)/2} zᵏ, correct below q^{r+1}.
  Same chain as LibMacMahonTP / LibJTPTrunc (base q² there). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MacMahonShift
import lib.JTPTrunc

namespace LibShiftTrunc
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibTPShift LibMacMahon LibMacMahonShift LibQPoch LibTPTrunc

variable {R : Type} (K : CRing R)

def corrS {S : Type} (T : CRing S) (q : S) (N k : Nat) : S :=
  sum (toSemi T) (fun b => T.mul (pw T q (tri (b + k) + (b + k) + tri b)) (T.mul (gb T q N (b + k)) (gb T q N b))) (rng (N + 1))

def rhsS {S : Type} (T : CRing S) (q : S) (N k : Nat) : S := T.mul (pw T q (tri (k + 1))) (gb T q (N + N) (N + k))

theorem shift_tp (N k M : Nat) (hk : k ≤ N) (d : Nat) (hd : d + (tri N + N * k) ≤ M) :
    coeff K M (corrS (tpR K M) (X K M) N k) d = coeff K M (rhsS (tpR K M) (X K M) N k) d := by
  have h := shift_scaled (tpR K M) (X K M) N k hk
  rw [(tpR K M).mul_comm (pw (tpR K M) (X K M) _) _, (tpR K M).mul_comm (pw (tpR K M) (X K M) _) _] at h
  exact cancel_Xpow K M _ _ _ h d hd

theorem trunc_corrS (M M' : Nat) (hM : M' ≤ M) (N k : Nat) :
    trunc K M M' (corrS (tpR K M) (X K M) N k) = corrS (tpR K M') (X K M') N k := by
  unfold corrS
  rw [trunc_sum K M M' hM]
  refine sum_ext (toSemi (tpR K M')) _ _ (fun b => ?_) _
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_gb K M M' hM, trunc_X K M M' hM]

theorem trunc_rhsS (M M' : Nat) (hM : M' ≤ M) (N k : Nat) :
    trunc K M M' (rhsS (tpR K M) (X K M) N k) = rhsS (tpR K M') (X K M') N k := by
  unfold rhsS
  rw [trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_X K M M' hM]

/-- **Truncated shifted Jacobi triple product (zᵏ coefficient).** -/
theorem jtp_shift (k r : Nat) :
    (tpR K r).mul (qp (tpR K r) (X K r) (k + r + k)) (corrS (tpR K r) (X K r) (k + r) k) = pw (tpR K r) (X K r) (tri (k + 1)) := by
  let N := k + r
  let C := tri N + N * k
  let M := r + C
  have hM : r ≤ M := Nat.le_add_right _ _
  have hbig : ∀ d, d ≤ r → coeff K M (corrS (tpR K M) (X K M) N k) d = coeff K M (rhsS (tpR K M) (X K M) N k) d :=
    fun d hd => shift_tp K N k M (Nat.le_add_right k r) d (Nat.add_le_add_right hd C)
  have hsmall : corrS (tpR K r) (X K r) N k = rhsS (tpR K r) (X K r) N k := by
    rw [← trunc_corrS K M r hM, ← trunc_rhsS K M r hM]
    exact trunc_eq_of_coeff K M r _ _ hbig
  show (tpR K r).mul _ (corrS (tpR K r) (X K r) N k) = _
  rw [hsmall]
  unfold rhsS
  have hq := qp_gb_one_nil (tpR K r) r (X K r) (fun n h => X_pow_high K r n h) (k + r + k)
  rw [show N + N = k + r + k + r by lib_nat]
  have swap3 : ∀ a b c : TP R r, (tpR K r).mul a ((tpR K r).mul b c) = (tpR K r).mul b ((tpR K r).mul a c) := by intro a b c; lib_ring
  rw [swap3, hq]
  exact ((tpR K r).mul_comm _ _).trans ((tpR K r).one_mul _)

end LibShiftTrunc

#print axioms LibShiftTrunc.shift_tp
#print axioms LibShiftTrunc.jtp_shift

#print axioms LibShiftTrunc.trunc_corrS
#print axioms LibShiftTrunc.trunc_rhsS
