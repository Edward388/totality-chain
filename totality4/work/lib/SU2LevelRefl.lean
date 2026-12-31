/-
  lib/SU2LevelRefl.lean — T46 shared library: the level-k walk counts W_k(m, n) (lib/SU2Walks) by one reflection
  at the top wall k + 1, valid while a walk cannot also reach the image of the bottom wall (m ≤ 2k + 2).
    add_cancel_l   left cancellation without propext
    level_refl     n + r = 2k + 2, n ≤ k + 1, m ≤ 2k + 2  ->  W_k(m, n) + Pw(m, 0, r) = Pw(m, 0, n)
    level_small    m ≤ k  ->  W_k(m, n) = Bf(m, n)
    level_refl_Bf  n + r = 2k + 2, n ≤ k + 1, m ≤ 2k + 2  ->  W_k(m, n) + Bf(m, r) = Bf(m, n)
    level_Fr       the same with free counts: W_k(m, n) + Fr(m, n + 2) + Fr(m, r) = Fr(m, n) + Fr(m, r + 2)
    lrefl_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2PathTot
import lib.SU2Walks

namespace LibSU2LevelRefl
open LibSatoTateExp (Bf)
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2PathRefl

theorem W_zero_eq : ∀ k n, W k 0 n = dl 0 n
  | _, 0 => rfl
  | _, _ + 1 => rfl

/-- Left cancellation (core Nat.add_left_cancel pulls propext). -/
theorem add_cancel_l : ∀ a b c : Nat, a + b = a + c → b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by rw [Nat.succ_add, Nat.succ_add] at h; exact add_cancel_l a b c (Nat.succ.inj h)

theorem no_r0 (k n : Nat) (hs : n + 0 = k + k + 2) (hn : n ≤ k + 1) : False :=
  have h : k + k + 2 ≤ k + 1 := hs ▸ hn
  Nat.not_succ_le_self (k + 1) (Nat.le_trans (Nat.le.intro (k := k) (by lib_nat)) h)

/-- **One reflection at the top wall.** -/
theorem level_refl (k : Nat) : ∀ m n r, n + r = k + k + 2 → n ≤ k + 1 → m ≤ k + k + 2 →
    W k m n + Pw m 0 r = Pw m 0 n
  | 0, n, r, hs, hn, _ => by
    rw [W_zero_eq]
    match r with
    | 0 => exact (no_r0 k n hs hn).elim
    | r + 1 => show dl 0 n + dl 0 (r + 1) = dl 0 n; rfl
  | m + 1, n, r, hs, hn, hm => by
    match Nat.lt_or_ge n (k + 1) with
    | Or.inr hge =>
      have e : n = k + 1 := Nat.le_antisymm hn hge
      subst e
      have er : r = k + 1 := add_cancel_l (k + 1) r (k + 1) (hs.trans (by lib_nat))
      subst er
      rw [W_top k (m + 1) (k + 1) (Nat.lt_succ_self k), Nat.zero_add]
    | Or.inl hlt =>
      have hm' : m ≤ k + k + 1 := Nat.le_of_succ_le_succ hm
      match n with
      | 0 =>
        have er : r = k + k + 1 + 1 := (Nat.zero_add r).symm.trans hs
        subst er
        show W k m 1 + (Pw m 0 (k + k + 1) + Pw m 0 (k + k + 1 + 2)) = Pw m 0 1
        rw [Pw_far m 0 (k + k + 1 + 2) (by rw [Nat.zero_add]; exact Nat.lt_succ_of_le (Nat.le_succ_of_le hm')),
          Nat.add_zero]
        exact level_refl k m 1 (k + k + 1) (by lib_nat) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ_of_le hm')
      | n + 1 =>
        have hn1 : n + 1 ≤ k := Nat.le_of_succ_le_succ hlt
        match r with
        | 0 => exact (no_r0 k (n + 1) hs hn).elim
        | r + 1 =>
          rw [W_succ k m n hn1]
          show W k m n + W k m (n + 2) + (Pw m 0 r + Pw m 0 (r + 2)) = Pw m 0 n + Pw m 0 (n + 2)
          have h1 := level_refl k m n (r + 2) (by rw [← hs]; lib_nat) (Nat.le_succ_of_le (Nat.le_of_succ_le hn1))
            (Nat.le_succ_of_le hm')
          have h2 := level_refl k m (n + 2) r (by rw [← hs]; lib_nat) (Nat.succ_le_succ hn1) (Nat.le_succ_of_le hm')
          rw [← h1, ← h2]
          generalize W k m n = a; generalize W k m (n + 2) = b; generalize Pw m 0 r = c; generalize Pw m 0 (r + 2) = d
          lib_nat

/-- **Below the level nothing is lost: W_k(m, n) = Bf(m, n) for m ≤ k.** -/
theorem level_small (k m n : Nat) (hm : m ≤ k) : W k m n = Bf m n := by
  match Nat.lt_or_ge (k + 1) n with
  | Or.inl h => rw [W_top k m n (Nat.lt_trans (Nat.lt_succ_self k) h), ← Pw_Bf,
      Pw_far m 0 n (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt hm (Nat.lt_trans (Nat.lt_succ_self k) h))]
  | Or.inr hn =>
    match Nat.le.dest hn with
    | ⟨d, hd⟩ =>
      have e := level_refl k m n (k + 1 + d) (by rw [show n + (k + 1 + d) = n + d + (k + 1) by lib_nat, hd]; lib_nat) hn
        (Nat.le_trans hm (Nat.le.intro (k := k + 2) (by lib_nat)))
      rw [Pw_far m 0 (k + 1 + d) (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
        (Nat.le_add_right _ _))), Nat.add_zero, Pw_Bf] at e
      exact e

/-- **The reflection in multiplicities: W_k(m, n) + Bf(m, r) = Bf(m, n).** -/
theorem level_refl_Bf (k m n r : Nat) (hs : n + r = k + k + 2) (hn : n ≤ k + 1) (hm : m ≤ k + k + 2) :
    W k m n + Bf m r = Bf m n := by
  rw [← Pw_Bf, ← Pw_Bf]; exact level_refl k m n r hs hn hm

/-- **The reflection with free counts: W_k(m, n) + Fr(m, n + 2) + Fr(m, r) = Fr(m, n) + Fr(m, r + 2).** -/
theorem level_Fr (k m n r : Nat) (hs : n + r = k + k + 2) (hn : n ≤ k + 1) (hm : m ≤ k + k + 2) :
    W k m n + Fr m (n + 2) + Fr m r = Fr m n + Fr m (r + 2) := by
  rw [← ballot m n, ← ballot m r, ← level_refl_Bf k m n r hs hn hm]
  generalize W k m n = a; generalize Bf m r = b; generalize Fr m (n + 2) = c; generalize Fr m (r + 2) = d
  lib_nat

/-- **Spot checks.** -/
theorem lrefl_check : W 2 6 0 + Bf 6 6 = Bf 6 0 ∧ W 2 6 2 + Bf 6 4 = Bf 6 2 ∧ W 3 3 1 = Bf 3 1 ∧ W 2 6 0 = 4 := by decide

end LibSU2LevelRefl

#print axioms LibSU2LevelRefl.add_cancel_l
#print axioms LibSU2LevelRefl.level_refl
#print axioms LibSU2LevelRefl.level_small
#print axioms LibSU2LevelRefl.level_refl_Bf
#print axioms LibSU2LevelRefl.level_Fr
#print axioms LibSU2LevelRefl.lrefl_check

#print axioms LibSU2LevelRefl.W_zero_eq
#print axioms LibSU2LevelRefl.no_r0
