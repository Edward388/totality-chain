/-
  lib/acc/AccLadPick.lean — T46 shared library, P vs NP cell 5' (round 1063, ladders and the first light band).
  Ladders for choosing thresholds layer by layer: lad G a M k = G^(M-k)(a) is non-increasing in k, at least a, at
  most G^M(a), and each rung inside is G of the next (iterG, lad, lad_dec, iter_ge, iter_mono, lad_ge,
  sub_succ_of_lt, lad_step, lad_top). The first light band as a function (decidable search, no choice): fl E M W m is
  the least k < m with M (E k) <= W, or m (fl, fl_spec); if the M values sum to at most W it is found (fl_ok).
    iterG, lad, fl (definitions); lad_dec, iter_ge, iter_mono, lad_ge, sub_succ_of_lt, lad_step, lad_top, fl_spec, fl_ok
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBandLayer
namespace LibAccLadPick
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccW60d3or (all_big)

/-- G iterated j times from a. -/
def iterG (G : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | j + 1 => G (iterG G a j)

/-- the ladder: D k = G^(M - k)(a), non-increasing in k, D M = a. -/
def lad (G : Nat → Nat) (a M k : Nat) : Nat := iterG G a (M - k)

theorem lad_dec (G : Nat → Nat) (hG : ∀ y, y ≤ G y) (a M k : Nat) : lad G a M (k + 1) ≤ lad G a M k := by
  show iterG G a (Nat.pred (M - k)) ≤ iterG G a (M - k)
  generalize M - k = j
  cases j with
  | zero => exact Nat.le_refl _
  | succ j => exact hG _

theorem iter_ge (G : Nat → Nat) (hG : ∀ y, y ≤ G y) (a : Nat) : ∀ j, a ≤ iterG G a j
  | 0 => Nat.le_refl a
  | j + 1 => Nat.le_trans (iter_ge G hG a j) (hG _)

theorem iter_mono (G : Nat → Nat) (hG : ∀ y, y ≤ G y) (a : Nat) : ∀ i j, i ≤ j → iterG G a i ≤ iterG G a j := by
  intro i j h
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    rw [← hc]
    clear hc h
    induction c with
    | zero => exact Nat.le_refl _
    | succ c ih => exact Nat.le_trans ih (hG _)

theorem lad_ge (G : Nat → Nat) (hG : ∀ y, y ≤ G y) (a M k : Nat) : a ≤ lad G a M k := iter_ge G hG a _

theorem sub_succ_of_lt : ∀ (k M : Nat), k < M → M - k = Nat.pred (M - k) + 1
  | 0, M, h => by
    cases M with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ M => rfl
  | k + 1, M, h => by
    cases M with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ M =>
      rw [Nat.succ_sub_succ]
      exact sub_succ_of_lt k M (Nat.lt_of_succ_lt_succ h)

/-- inside the ladder each rung is G of the next one. -/
theorem lad_step (G : Nat → Nat) (a M k : Nat) (hk : k < M) : lad G a M k = G (lad G a M (k + 1)) := by
  show iterG G a (M - k) = G (iterG G a (Nat.pred (M - k)))
  rw [sub_succ_of_lt k M hk]
  rfl

theorem lad_top (G : Nat → Nat) (hG : ∀ y, y ≤ G y) (a M k : Nat) : lad G a M k ≤ iterG G a M :=
  iter_mono G hG a _ _ (Nat.sub_le M k)

/-- first light band: the least k < m with M (E k) <= W, or m if none (decidable search, no choice). -/
def fl (E : Nat → Nat) (M W : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cond (Nat.blt (fl E M W m) m) (fl E M W m) (cond (Nat.ble (M * E m) W) m (m + 1))

theorem fl_spec (E : Nat → Nat) (M W : Nat) : ∀ m,
    (fl E M W m < m ∧ M * E (fl E M W m) ≤ W) ∨ (fl E M W m = m ∧ ∀ k, k < m → W < M * E k)
  | 0 => .inr ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | m + 1 => by
    show (cond (Nat.blt (fl E M W m) m) (fl E M W m) (cond (Nat.ble (M * E m) W) m (m + 1)) < m + 1 ∧
        M * E (cond (Nat.blt (fl E M W m) m) (fl E M W m) (cond (Nat.ble (M * E m) W) m (m + 1))) ≤ W) ∨
      (cond (Nat.blt (fl E M W m) m) (fl E M W m) (cond (Nat.ble (M * E m) W) m (m + 1)) = m + 1 ∧
        ∀ k, k < m + 1 → W < M * E k)
    match fl_spec E M W m with
    | .inl ⟨h1, h2⟩ =>
      have q : Nat.blt (fl E M W m) m = true := Nat.ble_eq_true_of_le h1
      rw [q]
      exact .inl ⟨Nat.lt_succ_of_lt h1, h2⟩
    | .inr ⟨h1, h2⟩ =>
      have q : Nat.blt (fl E M W m) m = false := by rw [h1]; exact LibAccSignQ.blt_ge m 0
      rw [q]
      cases e : Nat.ble (M * E m) W
      · refine .inr ⟨rfl, fun k hk => ?_⟩
        match Nat.lt_or_ge k m with
        | .inl l => exact h2 k l
        | .inr g =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) g]
          match Nat.lt_or_ge W (M * E m) with
          | .inl l => exact l
          | .inr g2 => rw [Nat.ble_eq_true_of_le g2] at e; exact absurd e (fun z => Bool.noConfusion z)
      · exact .inl ⟨Nat.lt_succ_self m, Nat.le_of_ble_eq_true e⟩

/-- **The first light band exists:** if the M values sum to at most W (M >= 1), fl finds k < M with M (E k) <= W. -/
theorem fl_ok (E : Nat → Nat) (W M : Nat) (hM : 0 < M) (hs : gsum E M ≤ W) :
    fl E M W M < M ∧ M * E (fl E M W M) ≤ W :=
  match fl_spec E M W M with
  | .inl h => h
  | .inr ⟨_, h⟩ =>
    have a := all_big E M W M h
    have b := Nat.le_trans a (Nat.mul_le_mul_left M hs)
    absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hM) b) (Nat.lt_irrefl _)

end LibAccLadPick

#print axioms LibAccLadPick.lad_dec
#print axioms LibAccLadPick.iter_ge
#print axioms LibAccLadPick.iter_mono
#print axioms LibAccLadPick.lad_ge
#print axioms LibAccLadPick.sub_succ_of_lt
#print axioms LibAccLadPick.lad_step
#print axioms LibAccLadPick.lad_top
#print axioms LibAccLadPick.fl_spec
#print axioms LibAccLadPick.fl_ok
