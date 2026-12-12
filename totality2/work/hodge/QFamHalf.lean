/-
  hodge/QFamHalf.lean — T41 cycle 768 (goal G479): for m = q·k = 2h and 0 < a < k with 0 < q·a < h, the character
  [a + i·k (i < q)] ⊔ [h + q·a, m − 2q·a] is balanced (computation: q = 2, 4, 6, 8, k < 40, no exception). It is
  QFam ⊔ Triple(q·a) with the complementary pair {q·a, m − q·a} cancelled — the m = 148 open orbit
  [1, 38, 75, 112, 78, 140] (Open148) is q = 4, k = 37, a = 1: balanced by this family, indecomposable by rfl.

  Lean 4 core plus hodge/QFam, hodge/Triple, hodge/PairBal (pair_bal), hodge/BalAppend, hodge/HalfGeneral (all_imp).
    bal_congr    same length and the same T_t for every t ⇒ same balance
    qfam_half    the statement
-/
import hodge.QFam

namespace QFamHalf
open Indecomp HalfGeneral BalAppend PairBal PermSum QFam GcdHand

theorem bal_congr (m : Nat) (X Y : List Nat) (ht : ∀ t, tsum m t X = tsum m t Y) (hl : X.length = Y.length)
    (hx : bal m X = true) : bal m Y = true := by
  unfold bal at *
  exact all_imp _ _ (fun t h => by rw [← ht t, ← hl]; exact h) _ hx

theorem qfam_half (q k a h : Nat) (hq : 0 < q) (hqk : q * k = h + h) (ha0 : 0 < a) (hak : a < k)
    (hqa0 : 0 < q * a) (hqa : q * a < h) :
    bal (q * k) (gl (fun i => a + i * k) q ++ [h + q * a, (h + h) - (q * a + q * a)]) = true := by
  have A := qfam_bal q k a hq ha0 hak
  have hh : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) hqa
  have ⟨h0, hh0⟩ : ∃ h0, h = h0 + 1 := by
    cases h with
    | zero => exact absurd hh (Nat.lt_irrefl 0)
    | succ h0 => exact ⟨h0, rfl⟩
  have B := Triple.triple_bal h0 (q * a) hqa0 (by rw [← hh0]; exact hqa)
  rw [← hh0, ← hqk] at B
  have AB := bal_append _ _ _ A B
  have hle : q * a ≤ q * k := by rw [hqk]; exact Nat.le_trans (Nat.le_of_lt hqa) (Nat.le_add_right h h)
  rw [← hqk]
  have hM : 0 < q * k := Nat.lt_of_lt_of_le hqa0 hle
  have ⟨m', hm'⟩ : ∃ m', q * k = m' + 1 := by
    cases hc : q * k with
    | zero => rw [hc] at hM; exact absurd hM (Nat.lt_irrefl 0)
    | succ m' => exact ⟨m', rfl⟩
  have hz : q * a + (q * k - q * a) = q * k := by rw [Nat.add_comm]; exact sub_add' _ _ hle
  have hz0 : 0 < q * k - q * a := by
    cases hc : q * k - q * a with
    | zero =>
      rw [hc, Nat.add_zero, hqk] at hz
      exact absurd hz (Nat.ne_of_lt (Nat.lt_of_lt_of_le hqa (Nat.le_add_right h h)))
    | succ c => exact Nat.succ_pos c
  have P : bal (q * k) [q * a, q * k - q * a] = true := by
    rw [hm'] at hz ⊢; exact pair_bal m' _ _ hz hqa0 (by rw [← hm']; exact hz0)
  apply bal_cancel _ [q * a, q * k - q * a] _ P
  apply bal_congr _ _ _ _ _ AB
  · intro t
    rw [tsum_app, tsum_app, tsum_app, tsum_app]
    show tsum (q * k) t (gl (fun i => a + i * k) q) + ((t * (q * k - q * a)) % (q * k) + 0)
        + ((t * (q * a)) % (q * k) + ((t * (h + q * a)) % (q * k) + ((t * (q * k - (q * a + q * a))) % (q * k) + 0)))
      = (t * (q * a)) % (q * k) + ((t * (q * k - q * a)) % (q * k) + 0)
        + (tsum (q * k) t (gl (fun i => a + i * k) q) + ((t * (h + q * a)) % (q * k) + ((t * (q * k - (q * a + q * a))) % (q * k) + 0)))
    lib_nat
  · rw [len_app, len_app, len_app, len_app, gl_len]
    show q + 1 + 3 = 2 + (q + 2)
    lib_nat

end QFamHalf

#print axioms QFamHalf.bal_congr
#print axioms QFamHalf.qfam_half
