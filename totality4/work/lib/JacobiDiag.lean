/-
  lib/JacobiDiag.lean — T46 shared library (G1086a): the two diagonal patterns of the finite triple product, collapsed.

  In R[X]/(X^{r+1}), N = 2r + 2, q = X:
    corrS_tp     corrS N k = X^{tri(k+1)}[2N;N+k]          (k ≤ N; ShiftTrunc's argument at general N)
    corrM N k = Σ_b X^{tri(b+k)+tri b+b}[N;b+k][N;b],   corrM_tp   corrM N k = X^{tri k}[2N;N+k]   (k ≤ N)
    collapseX    (X;X)_{2N'}·[2N';N'+j] = 1 when N' − j > r
    cubeP        (X;X)_{2N}·corrS N k = X^{tri(k+1)}       (k ≤ N)
    cubeM        (X;X)_{2N}·corrM N k = X^{tri k}           (k ≤ N)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentTrunc

namespace LibJacobiDiag
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibTPShift LibQPoch LibMacMahon LibMacMahonShift
  LibTPTrunc LibShiftTrunc LibJTPSum LibPentTrunc

variable {R : Type} (K : CRing R)

theorem corrS_tp (r N k : Nat) (hk : k ≤ N) : corrS (tpR K r) (X K r) N k = rhsS (tpR K r) (X K r) N k := by
  let C := tri N + N * k
  let M := r + C
  have hM : r ≤ M := Nat.le_add_right _ _
  have hbig : ∀ d, d ≤ r → coeff K M (corrS (tpR K M) (X K M) N k) d = coeff K M (rhsS (tpR K M) (X K M) N k) d :=
    fun d hd => shift_tp K N k M hk d (Nat.add_le_add_right hd C)
  rw [← trunc_corrS K M r hM, ← trunc_rhsS K M r hM]
  exact trunc_eq_of_coeff K M r _ _ hbig

def corrM {S : Type} (T : CRing S) (q : S) (N k : Nat) : S :=
  sum (toSemi T) (fun b => T.mul (pw T q (tri (b + k) + tri b + b)) (T.mul (gb T q N (b + k)) (gb T q N b))) (rng (N + 1))

theorem trunc_corrM (M M' : Nat) (hM : M' ≤ M) (N k : Nat) :
    trunc K M M' (corrM (tpR K M) (X K M) N k) = corrM (tpR K M') (X K M') N k := by
  unfold corrM
  rw [trunc_sum K M M' hM]
  refine sum_ext (toSemi (tpR K M')) _ _ (fun b => ?_) _
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_gb K M M' hM, trunc_X K M M' hM]

theorem corrM_scaled {S : Type} (T : CRing S) (q : S) (N k : Nat) : T.mul (pw T q k) (corrM T q N k) = corrS T q N k := by
  unfold corrM corrS
  refine Eq.trans (mul_sum (toSemi T) _ _ _) (sum_ext (toSemi T) _ _ (fun b => ?_) _)
  rw [show tri (b + k) + (b + k) + tri b = (tri (b + k) + tri b + b) + k by lib_nat, LibLucasDbl.pw_add' T q _ k]
  show T.mul (pw T q k) (T.mul (pw T q (tri (b + k) + tri b + b)) _) = _
  lib_ring

theorem corrM_tp (r N k : Nat) (hk : k ≤ N) :
    corrM (tpR K r) (X K r) N k = (tpR K r).mul (pw (tpR K r) (X K r) (tri k)) (gb (tpR K r) (X K r) (N + N) (N + k)) := by
  let M := r + k
  have hM : r ≤ M := Nat.le_add_right _ _
  have h : (tpR K M).mul (corrM (tpR K M) (X K M) N k) (pw (tpR K M) (X K M) k)
      = (tpR K M).mul ((tpR K M).mul (pw (tpR K M) (X K M) (tri k)) (gb (tpR K M) (X K M) (N + N) (N + k))) (pw (tpR K M) (X K M) k) := by
    have h1 := corrM_scaled (tpR K M) (X K M) N k
    rw [corrS_tp K M N k hk] at h1
    unfold rhsS at h1
    rw [show tri (k + 1) = tri k + k from rfl, LibLucasDbl.pw_add' (tpR K M) (X K M) (tri k) k] at h1
    rw [(tpR K M).mul_comm, h1]
    lib_ring
  have ht : trunc K M r ((tpR K M).mul (pw (tpR K M) (X K M) (tri k)) (gb (tpR K M) (X K M) (N + N) (N + k)))
      = (tpR K r).mul (pw (tpR K r) (X K r) (tri k)) (gb (tpR K r) (X K r) (N + N) (N + k)) := by
    rw [trunc_mul K M r hM, trunc_pw K M r hM, trunc_gb K M r hM, trunc_X K M r hM]
  rw [← trunc_corrM K M r hM, ← ht]
  exact trunc_eq_of_coeff K M r _ _ (fun d hd => cancel_Xpow K M _ _ k h d (Nat.add_le_add_right hd k))

theorem collapseX (r j d : Nat) (hd : r < d) :
    (tpR K r).mul (qp (tpR K r) (X K r) ((j + d) + (j + d))) (gb (tpR K r) (X K r) ((j + d) + (j + d)) ((j + d) + j)) = (tpR K r).one := by
  have nil : ∀ m, r ≤ m → ∀ n, m < n → pw (tpR K r) (X K r) n = (tpR K r).zero :=
    fun m hm n hn => X_pow_high K r n (Nat.lt_of_le_of_lt hm hn)
  rw [show (j + d) + (j + d) = ((j + d) + j) + d by lib_nat,
    qp_tail (tpR K r) (X K r) ((j + d) + j)
      (nil _ (Nat.le_trans (Nat.le_of_lt hd) (Nat.le_trans (Nat.le_add_left d j) (Nat.le_add_right _ _)))) d]
  exact qp_gb_one_nil (tpR K r) d (X K r) (nil d (Nat.le_of_lt hd)) ((j + d) + j)

theorem tri_ge : ∀ k, k ≤ tri k + 1
  | 0 => Nat.zero_le _
  | k + 1 => by
    show k + 1 ≤ tri k + k + 1
    exact Nat.succ_le_succ (Nat.le_add_left k (tri k))

theorem gap2 (r k d : Nat) (hk : k ≤ r + 1) (hd0 : r + r + 2 = k + d) : r < d := by
  have hd : (r + 1) + (r + 1) = k + d := by rw [← hd0]; lib_nat
  have h1 : k + d ≤ (r + 1) + d := Nat.add_le_add_right hk d
  rw [← hd] at h1
  exact le_cancel_l (r + 1) h1

theorem big_tri (r k : Nat) (hk : r + 2 ≤ k) : r < tri k :=
  Nat.le_of_succ_le_succ (Nat.le_trans hk (tri_ge k))

theorem col_or_zero (r k e : Nat) (hk : k ≤ r + r + 2) (he : r + 2 ≤ k → r < e) :
    (tpR K r).mul (qp (tpR K r) (X K r) ((r + r + 2) + (r + r + 2)))
      ((tpR K r).mul (pw (tpR K r) (X K r) e) (gb (tpR K r) (X K r) ((r + r + 2) + (r + r + 2)) ((r + r + 2) + k)))
      = pw (tpR K r) (X K r) e := by
  cases Nat.lt_or_ge (r + 1) k with
  | inl hlt =>
    rw [X_pow_high K r e (he hlt)]
    lib_ring
  | inr hle =>
    obtain ⟨d, hd⟩ := exists_add hk
    have hc := collapseX K r k d (gap2 r k d hle hd)
    rw [hd]
    rw [show (tpR K r).mul (qp (tpR K r) (X K r) ((k + d) + (k + d)))
          ((tpR K r).mul (pw (tpR K r) (X K r) e) (gb (tpR K r) (X K r) ((k + d) + (k + d)) ((k + d) + k)))
        = (tpR K r).mul (pw (tpR K r) (X K r) e)
          ((tpR K r).mul (qp (tpR K r) (X K r) ((k + d) + (k + d))) (gb (tpR K r) (X K r) ((k + d) + (k + d)) ((k + d) + k))) by lib_ring, hc]
    lib_ring

theorem cubeP (r k : Nat) (hk : k ≤ r + r + 2) :
    (tpR K r).mul (qp (tpR K r) (X K r) ((r + r + 2) + (r + r + 2))) (corrS (tpR K r) (X K r) (r + r + 2) k) = pw (tpR K r) (X K r) (tri (k + 1)) := by
  rw [corrS_tp K r (r + r + 2) k hk]
  exact col_or_zero K r k (tri (k + 1)) hk (fun h => Nat.lt_of_lt_of_le (big_tri r k h) (Nat.le_add_right (tri k) k))

theorem cubeM (r k : Nat) (hk : k ≤ r + r + 2) :
    (tpR K r).mul (qp (tpR K r) (X K r) ((r + r + 2) + (r + r + 2))) (corrM (tpR K r) (X K r) (r + r + 2) k) = pw (tpR K r) (X K r) (tri k) := by
  rw [corrM_tp K r (r + r + 2) k hk]
  exact col_or_zero K r k (tri k) hk (fun h => big_tri r k h)

end LibJacobiDiag

#print axioms LibJacobiDiag.corrM_tp
#print axioms LibJacobiDiag.cubeP
#print axioms LibJacobiDiag.cubeM

#print axioms LibJacobiDiag.corrS_tp
#print axioms LibJacobiDiag.trunc_corrM
#print axioms LibJacobiDiag.corrM_scaled
#print axioms LibJacobiDiag.collapseX
#print axioms LibJacobiDiag.tri_ge
#print axioms LibJacobiDiag.gap2
#print axioms LibJacobiDiag.big_tri
#print axioms LibJacobiDiag.col_or_zero
