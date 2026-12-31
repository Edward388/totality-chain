/-
  lib/PentCoeff.lean — T46 shared library (G1082c): each diagonal of the finite pentagonal double sum in closed form (truncated ring).

  In R[X]/(X^{r+1}) with t = X, x = X³, k ≤ N (resp. k + 1 ≤ N):
    diagP_tp     diagP N k = (−1)ᵏ X^{3tri k + 2k}[2N; N+k]_x
    diagM_tp     diagM N k = (−1)^{k+1} X^{3tri(k+1) + k + 1}[2N; N+k+1]_x
  (PentDiag + MacMahonShift.shift_scaled with q = X³ at a large degree, cancel X^c (TPShift.cancel_Xpow), truncate.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentDiag
import lib.JTPSum

namespace LibPentCoeff
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibTPShift LibQPoch LibMacMahon LibMacMahonShift LibTPTrunc LibShiftTrunc LibPentDiag LibJTPSum

variable {R : Type} (K : CRing R)

theorem trunc_aP (M M' : Nat) (hM : M' ≤ M) (N i : Nat) : trunc K M M' (aP (tpR K M) (X K M) N i) = aP (tpR K M') (X K M') N i := by
  unfold aP
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_pw K M M' hM,
    trunc_pw K M M' hM, trunc_neg K M M' hM, trunc_mul K M M' hM, trunc_X K M M' hM]

theorem trunc_bP (M M' : Nat) (hM : M' ≤ M) (N j : Nat) : trunc K M M' (bP (tpR K M) (X K M) N j) = bP (tpR K M') (X K M') N j := by
  unfold bP
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_pw K M M' hM,
    trunc_pw K M M' hM, trunc_neg K M M' hM, trunc_X K M M' hM]

theorem trunc_diagP (M M' : Nat) (hM : M' ≤ M) (N k : Nat) : trunc K M M' (diagP (tpR K M) (X K M) N k) = diagP (tpR K M') (X K M') N k := by
  unfold diagP
  rw [trunc_sum K M M' hM]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun b => by rw [trunc_mul K M M' hM, trunc_aP K M M' hM, trunc_bP K M M' hM]) _

theorem trunc_diagM (M M' : Nat) (hM : M' ≤ M) (N k : Nat) : trunc K M M' (diagM (tpR K M) (X K M) N k) = diagM (tpR K M') (X K M') N k := by
  unfold diagM
  rw [trunc_sum K M M' hM]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun b => by rw [trunc_mul K M M' hM, trunc_aP K M M' hM, trunc_bP K M M' hM]) _

def rP {S : Type} (T : CRing S) (t : S) (N k : Nat) : S :=
  T.mul (pw T (T.neg T.one) k) (T.mul (pw T t (tri k + tri k + tri k + (k + k))) (gb T (pw T t 3) (N + N) (N + k)))

def rM {S : Type} (T : CRing S) (t : S) (N k : Nat) : S :=
  T.mul (pw T (T.neg T.one) (k + 1)) (T.mul (pw T t (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1))) (gb T (pw T t 3) (N + N) (N + (k + 1))))

theorem trunc_rP (M M' : Nat) (hM : M' ≤ M) (N k : Nat) : trunc K M M' (rP (tpR K M) (X K M) N k) = rP (tpR K M') (X K M') N k := by
  unfold rP
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_pw K M M' hM,
    trunc_neg K M M' hM, trunc_one K M M' hM, trunc_X K M M' hM]

theorem trunc_rM (M M' : Nat) (hM : M' ≤ M) (N k : Nat) : trunc K M M' (rM (tpR K M) (X K M) N k) = rM (tpR K M') (X K M') N k := by
  unfold rM
  rw [trunc_mul K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_pw K M M' hM, trunc_gb K M M' hM, trunc_pw K M M' hM,
    trunc_neg K M M' hM, trunc_one K M M' hM, trunc_X K M M' hM]

/-- big-degree identity: X^{3C+k}·diagP = X^{3C+k}·rP -/
theorem diagP_scaled {S : Type} (T : CRing S) (t : S) (N k : Nat) (hk : k ≤ N) :
    T.mul (diagP T t N k) (pw T t (3 * (tri N + N * k) + k)) = T.mul (rP T t N k) (pw T t (3 * (tri N + N * k) + k)) := by
  have hd := diagP_eq T t N k
  have hs := shift_scaled T (pw T t 3) N k hk
  have p1 : pw T t (3 * (tri N + N * k) + k) = T.mul (pw T (pw T t 3) (tri N + N * k)) (pw T t k) := by
    rw [pw_add' T t (3 * (tri N + N * k)) k, ← pw_pw]
  have p2 : pw T (pw T t 3) (tri (k + 1)) = T.mul (pw T t (tri k + tri k + tri k + (k + k))) (pw T t k) := by
    rw [pw_pw, ← pw_add' T t]
    show pw T t (3 * (tri k + k)) = _
    rw [show 3 * (tri k + k) = tri k + tri k + tri k + (k + k) + k by lib_nat]
  rw [p1]
  unfold rP
  have e : T.mul (diagP T t N k) (T.mul (pw T (pw T t 3) (tri N + N * k)) (pw T t k))
      = T.mul (pw T (pw T t 3) (tri N + N * k)) (T.mul (pw T t k) (diagP T t N k)) := by lib_ring
  rw [e, hd]
  have e2 : T.mul (pw T (pw T t 3) (tri N + N * k)) (T.mul (pw T (T.neg T.one) k) (corrS T (pw T t 3) N k))
      = T.mul (pw T (T.neg T.one) k) (T.mul (pw T (pw T t 3) (tri N + N * k)) (corrS T (pw T t 3) N k)) := by lib_ring
  rw [e2]
  unfold corrS
  rw [hs, p2]
  lib_ring

theorem diagM_scaled {S : Type} (T : CRing S) (t : S) (N k : Nat) (hk : k + 1 ≤ N) :
    T.mul (diagM T t N k) (pw T t (3 * (tri N + N * (k + 1)) + (k + k + 2)))
      = T.mul (rM T t N k) (pw T t (3 * (tri N + N * (k + 1)) + (k + k + 2))) := by
  have hd := diagM_eq T t N k
  have hs := shift_scaled T (pw T t 3) N (k + 1) hk
  have p1 : pw T t (3 * (tri N + N * (k + 1)) + (k + k + 2)) = T.mul (pw T (pw T t 3) (tri N + N * (k + 1))) (pw T t (k + k + 2)) := by
    rw [pw_add' T t (3 * (tri N + N * (k + 1))) (k + k + 2), ← pw_pw]
  have p2 : pw T (pw T t 3) (tri (k + 1 + 1)) = T.mul (pw T t (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1))) (pw T t (k + k + 2)) := by
    rw [pw_pw, ← pw_add' T t]
    show pw T t (3 * (tri (k + 1) + (k + 1))) = _
    rw [show 3 * (tri (k + 1) + (k + 1)) = tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1) + (k + k + 2) by lib_nat]
  rw [p1]
  unfold rM
  have e : T.mul (diagM T t N k) (T.mul (pw T (pw T t 3) (tri N + N * (k + 1))) (pw T t (k + k + 2)))
      = T.mul (pw T (pw T t 3) (tri N + N * (k + 1))) (T.mul (pw T t (k + k + 2)) (diagM T t N k)) := by lib_ring
  rw [e, hd]
  have e2 : T.mul (pw T (pw T t 3) (tri N + N * (k + 1))) (T.mul (pw T (T.neg T.one) (k + 1)) (corrS T (pw T t 3) N (k + 1)))
      = T.mul (pw T (T.neg T.one) (k + 1)) (T.mul (pw T (pw T t 3) (tri N + N * (k + 1))) (corrS T (pw T t 3) N (k + 1))) := by lib_ring
  rw [e2]
  unfold corrS
  rw [hs, p2]
  lib_ring

/-- **Each diagonal in closed form**, in R[X]/(X^{r+1}). -/
theorem diagP_tp (r N k : Nat) (hk : k ≤ N) : diagP (tpR K r) (X K r) N k = rP (tpR K r) (X K r) N k := by
  let c := 3 * (tri N + N * k) + k
  let M := r + c
  have hM : r ≤ M := Nat.le_add_right _ _
  have h := diagP_scaled (tpR K M) (X K M) N k hk
  rw [← trunc_diagP K M r hM, ← trunc_rP K M r hM]
  exact trunc_eq_of_coeff K M r _ _ (fun d hd => cancel_Xpow K M _ _ c h d (Nat.add_le_add_right hd c))

theorem diagM_tp (r N k : Nat) (hk : k + 1 ≤ N) : diagM (tpR K r) (X K r) N k = rM (tpR K r) (X K r) N k := by
  let c := 3 * (tri N + N * (k + 1)) + (k + k + 2)
  let M := r + c
  have hM : r ≤ M := Nat.le_add_right _ _
  have h := diagM_scaled (tpR K M) (X K M) N k hk
  rw [← trunc_diagM K M r hM, ← trunc_rM K M r hM]
  exact trunc_eq_of_coeff K M r _ _ (fun d hd => cancel_Xpow K M _ _ c h d (Nat.add_le_add_right hd c))

end LibPentCoeff

#print axioms LibPentCoeff.trunc_diagP
#print axioms LibPentCoeff.diagP_scaled
#print axioms LibPentCoeff.diagM_scaled
#print axioms LibPentCoeff.diagP_tp
#print axioms LibPentCoeff.diagM_tp

#print axioms LibPentCoeff.trunc_aP
#print axioms LibPentCoeff.trunc_bP
#print axioms LibPentCoeff.trunc_diagM
#print axioms LibPentCoeff.trunc_rP
#print axioms LibPentCoeff.trunc_rM
