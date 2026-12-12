/-
  hodge/StdGeneral.lean — T41 cycle 104: standard characters are Hodge, for every m (character half of
  Aoki–Shioda), in sum form.

  Lean 4 core plus hodge/StdSum, hodge/Reindex, lib/Semi. Let d = d′+1, q = q′+1, m = dq, t a unit mod d
  (t·t′ ≡ 1 mod d), a any, x = ⟨ta⟩_m written x = r + sq with 0 < r < q, and c ≡ −da (mod m). Then
      Σ_{k<d} ⟨t(a + kq)⟩_m + ⟨tc⟩_m = m + q·Σ_{j<d} j,     i.e.   2·T_t(std) = (d + 1)·m.
    shift_mod     ⟨x + (tk)q⟩_m = ⟨x + ⟨tk⟩_d q⟩_m
    t_sum         Σ_k ⟨t(a + kq)⟩_m = Σ_j (r + jq)
    neg_term      ⟨tc⟩_m = m − dr          (as: ⟨tc⟩_m + dr = m)
    std_hodge     the identity above;  std_hodge2: 2T = (d + 1)m
-/
import hodge.StdSum
import lib.Semi

namespace StdGeneral
open FTAChain FrobChain QRChain ESChain Reindex StdSum

theorem tsum_j (d' q' r : Nat) : sumTo (d' + 1) (fun j => r + j * (q' + 1))
    = (d' + 1) * r + (q' + 1) * sumTo (d' + 1) (fun j => j) := by
  have : ∀ n, sumTo n (fun j => r + j * (q' + 1)) = n * r + (q' + 1) * sumTo n (fun j => j) := by
    intro n; induction n with
    | zero => show 0 = 0 * r + (q' + 1) * 0; lib_nat
    | succ n ih =>
      show sumTo n (fun j => r + j * (q' + 1)) + (r + n * (q' + 1)) = (n + 1) * r + (q' + 1) * (sumTo n (fun j => j) + n)
      rw [ih]; lib_nat
  exact this _

theorem two_sum : ∀ n, sumTo n (fun j => j) + sumTo n (fun j => j) + n = n * n
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun j => j) + n + (sumTo n (fun j => j) + n) + (n + 1) = (n + 1) * (n + 1)
    have ih := two_sum n
    have e : sumTo n (fun j => j) + n + (sumTo n (fun j => j) + n) + (n + 1)
        = (sumTo n (fun j => j) + sumTo n (fun j => j) + n) + (n + n + 1) := by lib_nat
    rw [e, ih]; lib_nat

theorem shift_mod (d' q' x t k : Nat) :
    rem ((d' + 1) * (q' + 1)) (x + (t * k) * (q' + 1))
      = rem ((d' + 1) * (q' + 1)) (x + rem (d' + 1) (t * k) * (q' + 1)) := by
  have ⟨c, ρ, _, hk, _, hrem⟩ := rem_spec d' (t * k)
  have hM : (d' + 1) * (q' + 1) = (d' * (q' + 1) + q') + 1 := by lib_nat
  rw [hrem, hk, hM]
  rw [show x + (c * (d' + 1) + ρ) * (q' + 1) = c * ((d' * (q' + 1) + q') + 1) + (x + ρ * (q' + 1)) by lib_nat,
    rem_add_mul]

/-- The k-sum: Σ_k ⟨t(a + kq)⟩_m = Σ_j (r + jq). -/
theorem t_sum (d' q' t t' a r s : Nat) (hd : 0 < d') (ht : rem (d' + 1) (t' * t) = 1)
    (hx : rem ((d' + 1) * (q' + 1)) (t * a) = r + s * (q' + 1)) (hr : r < q' + 1) :
    sumTo (d' + 1) (fun k => rem ((d' + 1) * (q' + 1)) (t * (a + k * (q' + 1))))
      = sumTo (d' + 1) (fun j => r + j * (q' + 1)) := by
  have hM : (d' + 1) * (q' + 1) = (d' * (q' + 1) + q') + 1 := by lib_nat
  -- ⟨t(a + kq)⟩ = ⟨x + ⟨tk⟩_d q⟩ with x = ⟨ta⟩
  have p1 : ∀ k, rem ((d' + 1) * (q' + 1)) (t * (a + k * (q' + 1)))
      = (fun j => rem ((d' + 1) * (q' + 1)) (r + s * (q' + 1) + j * (q' + 1))) (rem (d' + 1) (t * k)) := by
    intro k
    show _ = rem ((d' + 1) * (q' + 1)) (r + s * (q' + 1) + rem (d' + 1) (t * k) * (q' + 1))
    rw [← hx, ← shift_mod d' q' _ t k, hM]
    rw [show t * (a + k * (q' + 1)) = t * a + (t * k) * (q' + 1) by lib_nat]
    exact rem_add_congr _ _ _ _ (rem_idem _ _).symm
  rw [sum_ext _ _ _ (fun k _ => p1 k)]
  refine (reindex (d' + 1) (fun j => rem ((d' + 1) * (q' + 1)) (r + s * (q' + 1) + j * (q' + 1))) (fun k => rem (d' + 1) (t * k)) (fun j => rem (d' + 1) (t' * j))
    (fun k _ => rem_lt' d' _) (fun j _ => rem_lt' d' _)
    (fun k hk => by
      show rem (d' + 1) (t' * rem (d' + 1) (t * k)) = k
      rw [rem_mul_congr' d' _ _ t' (rem_idem d' _), show t' * (t * k) = (t' * t) * k by lib_nat,
        rem_mul_congr d' _ 1 k (ht.trans (rem_one d' hd).symm), Nat.one_mul, rem_of_lt _ _ hk])
    (fun j hj => by
      show rem (d' + 1) (t * rem (d' + 1) (t' * j)) = j
      rw [rem_mul_congr' d' _ _ t (rem_idem d' _), show t * (t' * j) = (t' * t) * j by lib_nat,
        rem_mul_congr d' _ 1 j (ht.trans (rem_one d' hd).symm), Nat.one_mul, rem_of_lt _ _ hj])).trans ?_
  exact rot_sum d' q' r s hr

theorem sum_is_M (M' x y : Nat) (hx : x < M' + 1) (hy : y < M' + 1) (hy0 : 0 < y)
    (h : rem (M' + 1) (x + y) = 0) : x + y = M' + 1 := by
  cases dv_of_rem_zero _ _ h with
  | intro q hq =>
    match q, hq with
    | 0, hq => rw [Nat.zero_mul] at hq; exact absurd (Nat.eq_zero_of_add_eq_zero_left hq) (Nat.ne_of_gt hy0)
    | 1, hq => rw [hq, Nat.one_mul]
    | q + 2, hq =>
      have l : x + y < (M' + 1) + (M' + 1) := Nat.add_lt_add hx hy
      have g : (M' + 1) + (M' + 1) ≤ (q + 2) * (M' + 1) := by
        rw [show (q + 2) * (M' + 1) = q * (M' + 1) + ((M' + 1) + (M' + 1)) by lib_nat]; exact Nat.le_add_left _ _
      rw [hq] at l; exact absurd (Nat.lt_of_lt_of_le l g) (Nat.lt_irrefl _)

/-- ⟨tc⟩_m + d·r = m  for c ≡ −da. -/
theorem neg_term (d' q' t a c r s : Nat) (hc : rem ((d' + 1) * (q' + 1)) (c + (d' + 1) * a) = 0)
    (hx : rem ((d' + 1) * (q' + 1)) (t * a) = r + s * (q' + 1)) (hr : r < q' + 1) (hr0 : 0 < r) :
    rem ((d' + 1) * (q' + 1)) (t * c) + (d' + 1) * r = (d' + 1) * (q' + 1) := by
  have hM : (d' + 1) * (q' + 1) = (d' * (q' + 1) + q') + 1 := by lib_nat
  rw [hM] at hc hx ⊢
  -- rem(t d a) = rem(d r)
  have e1 : rem (d' * (q' + 1) + q' + 1) (t * ((d' + 1) * a)) = rem (d' * (q' + 1) + q' + 1) ((d' + 1) * r) := by
    rw [show t * ((d' + 1) * a) = (d' + 1) * (t * a) by lib_nat,
      rem_mul_congr' _ _ _ (d' + 1) (rem_idem _ (t * a)).symm, hx,
      show (d' + 1) * (r + s * (q' + 1)) = s * (d' * (q' + 1) + q' + 1) + (d' + 1) * r by lib_nat, rem_add_mul]
  have z : rem (d' * (q' + 1) + q' + 1) (t * c + (d' + 1) * r) = 0 := by
    rw [rem_add_congr' _ _ _ (t * c) e1.symm, show t * c + t * ((d' + 1) * a) = t * (c + (d' + 1) * a) by lib_nat,
      rem_mul_congr' _ _ _ t (rem_idem _ _).symm, hc, Nat.mul_zero]; rfl
  apply sum_is_M
  · exact rem_lt' _ _
  · rw [← hM]
    have : (d' + 1) * r < (d' + 1) * (q' + 1) := Nat.mul_lt_mul_of_pos_left hr (Nat.zero_lt_succ d')
    exact this
  · exact Nat.mul_pos (Nat.zero_lt_succ d') hr0
  · rw [rem_add_congr _ _ (t * c) _ (rem_idem _ _)]; exact z

/-- **Standard characters are Hodge, every m**:  2·(Σ_k ⟨t(a+kq)⟩_m + ⟨tc⟩_m) = (d + 1)·m. -/
theorem std_hodge (d' q' t t' a c r s : Nat) (hd : 0 < d') (ht : rem (d' + 1) (t' * t) = 1)
    (hc : rem ((d' + 1) * (q' + 1)) (c + (d' + 1) * a) = 0)
    (hx : rem ((d' + 1) * (q' + 1)) (t * a) = r + s * (q' + 1)) (hr : r < q' + 1) (hr0 : 0 < r) :
    2 * (sumTo (d' + 1) (fun k => rem ((d' + 1) * (q' + 1)) (t * (a + k * (q' + 1))))
        + rem ((d' + 1) * (q' + 1)) (t * c)) = (d' + 2) * ((d' + 1) * (q' + 1)) := by
  rw [t_sum d' q' t t' a r s hd ht hx hr, tsum_j]
  have n := neg_term d' q' t a c r s hc hx hr hr0
  have ts := two_sum (d' + 1)
  revert n ts
  generalize rem ((d' + 1) * (q' + 1)) (t * c) = X
  generalize sumTo (d' + 1) (fun j => j) = S
  intro n ts
  -- 2((d+1) r + q S + X) = 2(qS + m) since X + dr = m;  2qS = q(d² − d)
  have e : 2 * ((d' + 1) * r + (q' + 1) * S + X) = (q' + 1) * (S + S) + 2 * (X + (d' + 1) * r) := by lib_nat
  rw [e, n]
  apply add_left_cancel' ((q' + 1) * (d' + 1))
  have e3 : (q' + 1) * (d' + 1) + ((q' + 1) * (S + S) + 2 * ((d' + 1) * (q' + 1)))
      = (q' + 1) * (S + S + (d' + 1)) + 2 * ((d' + 1) * (q' + 1)) := by lib_nat
  rw [e3, ts]; lib_nat

end StdGeneral

#print axioms StdGeneral.tsum_j
#print axioms StdGeneral.two_sum
#print axioms StdGeneral.shift_mod
#print axioms StdGeneral.t_sum
#print axioms StdGeneral.sum_is_M
#print axioms StdGeneral.neg_term
#print axioms StdGeneral.std_hodge
