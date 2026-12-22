import lib.acc.AccGenMain
/-
  lib/acc/AccWinFac.lean — T46 shared library, P vs NP cell 5' (round 343, wall W58': general targets MOD_q).
  Exact window sizes. Every Chevalley–Warning / Lucas window block of AccGenMain has size exactly 3^k · d with
  1 ≤ d ≤ 4 (win_fac). Since 3^k is invertible mod 5, the class |block| mod 5 determines d (inj5), so all alive windows
  of one mod-5 class have the same exact size.
    win_fac, small5, inj5
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccWinFac
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccCompress (winS cntA hitS cntA_succ hit_ge fib_win)
open LibAccBlocks (fibN)
open LibAccMixedWin (alvE)
open LibAccESym (esL cntNZ es_ch)
open LibAccLucasT (pw3 digits_zero)
open LibAccMixedMain (add_sub_l cnt_le cnt_pos md5_pw3)
open LibAccGenMain (Ew xw fw cwG_fn win_cnt)

/-- **Every window block has size 3^k · d with 1 ≤ d ≤ 4.** -/
theorem win_fac (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k : Nat) (hs : Gs.length < 2 * pw3 k) (w : Nat) :
    ∃ d, 0 < d ∧ d < 5 ∧ winS (2 * Gs.length + pw3 k) (Ew Gs k) (fun _ => 1) w = pw3 k * d := by
  rw [win_cnt]
  have r := cwG_fn Gs k w
  have dz : ∀ t, t < k → md 3 (LibAccWalshCount5.ch (cntNZ (xw Gs k w) (2 * Gs.length + pw3 k)) (pw3 t)) = 0 := by
    intro t ht
    have e := r.2.2 (Gs.length + t) (Nat.add_lt_add_left ht _)
    have hb : Nat.ble (Gs.length + t + 1) Gs.length = false := by
      cases q : Nat.ble (Gs.length + t + 1) Gs.length
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ t)))
    have q : fw Gs (2 * Gs.length + pw3 k) w (Gs.length + t) = esL (2 * Gs.length + pw3 k) (pw3 t) := by
      show cond (Nat.ble (Gs.length + t + 1) Gs.length) _ (esL _ (pw3 (Gs.length + t - Gs.length))) = _
      rw [hb, add_sub_l]; rfl
    rw [q, es_ch _ r.1] at e
    exact e
  match digits_zero k _ dz with
  | ⟨c, hc⟩ =>
    have pos := cnt_pos _ _ r.2.1
    have le := cnt_le (xw Gs k w) (2 * Gs.length + pw3 k)
    rw [hc] at pos le
    refine ⟨c, ?_, ?_, hc⟩
    · cases c with
      | zero => rw [Nat.mul_zero] at pos; exact absurd pos (Nat.lt_irrefl 0)
      | succ c => exact Nat.succ_pos c
    · match Nat.lt_or_ge c 5 with
      | .inl h => exact h
      | .inr h =>
        have : pw3 k * 5 ≤ pw3 k * c := Nat.mul_le_mul_left _ h
        have big : 2 * Gs.length + pw3 k < pw3 k * 5 := by
          rw [show pw3 k * 5 = 2 * (2 * pw3 k) + pw3 k by lib_nat]
          exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hs (by decide)) _
        exact absurd (Nat.lt_of_lt_of_le big (Nat.le_trans this le)) (Nat.lt_irrefl _)

theorem small5 (d : Nat) (h1 : 0 < d) (h2 : d < 5) : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
  match d, h1, h2 with
  | 1, _, _ => exact Or.inl rfl
  | 2, _, _ => exact Or.inr (Or.inl rfl)
  | 3, _, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 4, _, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | 0, h, _ => exact absurd h (Nat.lt_irrefl 0)
  | k + 5, _, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

/-- **3^k is invertible mod 5: md 5 (P d) = md 5 (P d') with d, d' ∈ 1..4 forces d = d'.** -/
theorem inj5 (P d d' : Nat) (hP : md 5 P ≠ 0) (h1 : 0 < d) (h2 : d < 5) (h1' : 0 < d') (h2' : d' < 5)
    (e : md 5 (P * d) = md 5 (P * d')) : d = d' := by
  rw [← LibMod.md_mul_l (by decide : 0 < 5), ← LibMod.md_mul_l (by decide : 0 < 5) P d'] at e
  have hl := md_lt (by decide : 0 < 5) P
  revert e hP
  generalize md 5 P = p at hl
  intro hP e
  match p, hl, small5 d h1 h2, small5 d' h1' h2' with
  | 0, _, _, _ => exact absurd rfl hP
  | 1, _, .inl a, .inl b => rw [a, b]
  | 1, _, .inl a, .inr (.inl b) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inl a, .inr (.inr (.inl b)) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inl a, .inr (.inr (.inr b)) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inl a), .inl b => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inl a), .inr (.inl b) => rw [a, b]
  | 1, _, .inr (.inl a), .inr (.inr (.inl b)) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inl a), .inr (.inr (.inr b)) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inl a)), .inl b => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inl a)), .inr (.inl b) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inl a)), .inr (.inr (.inl b)) => rw [a, b]
  | 1, _, .inr (.inr (.inl a)), .inr (.inr (.inr b)) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inr a)), .inl b => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inr a)), .inr (.inl b) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inr a)), .inr (.inr (.inl b)) => rw [a, b] at e; exact absurd e (by decide)
  | 1, _, .inr (.inr (.inr a)), .inr (.inr (.inr b)) => rw [a, b]
  | p + 2, hp, a, b =>
    have key : ∀ x y : Nat, (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) → (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) →
        ∀ r, r < 3 → md 5 ((r + 2) * x) = md 5 ((r + 2) * y) → x = y := by
      intro x y hx hy r hr
      match r, hr with
      | 0, _ =>
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide
      | 1, _ =>
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide
      | 2, _ =>
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide
      | r + 3, h => exact absurd h (fun q => Nat.not_lt_zero r (Nat.lt_of_add_lt_add_right (show r + 3 < 0 + 3 from q)))
    exact key d d' a b p (Nat.lt_of_add_lt_add_right (show p + 2 < 3 + 2 from hp)) e

end LibAccWinFac

#print axioms LibAccWinFac.win_fac
#print axioms LibAccWinFac.small5
#print axioms LibAccWinFac.inj5
