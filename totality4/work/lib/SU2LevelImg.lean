/-
  lib/SU2LevelImg.lean — T46 shared library: the level-k walk counts W_k(m, n) (lib/SU2Walks) for every m, by the
  images of the top wall k + 1 under translation by K = 2k + 4 (the bottom wall is already built into Pw).
    A k J m x      Σ_(j<J) Pw(m, 0, x + jK)
    A_step         A k J (m+1) (x+1) = A k J m x + A k J m (x+2)
    A_base0        A k (J+1) 0 x = dl 0 x
    A_bottom       A k (J+1) (m+1) 0 + Pw(m, 0, 2k+3 + JK) = A k (J+1) m 1 + A k (J+1) m (2k+3)
    level_images   n + r = 2k + 2, n ≤ k + 1, m + 2 ≤ JK  ->  W_k(m, n) + A k J m r = A k J m n
    level_exact    n + r = 2k + 2, n ≤ k + 1  ->  W_k(m, n) + A k (m+1) m r = A k (m+1) m n   (every m)
    limg_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelRefl

namespace LibSU2LevelImg
open LibSatoTateExp (Bf)
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2PathRefl LibSU2LevelRefl

/-- Σ_(j<J) Pw(m, 0, x + j (2k + 4)). -/
def A (k J m x : Nat) : Nat := sN (fun j => Pw m 0 (x + j * (k + k + 4))) J

theorem Pw_succ0 (m y : Nat) : Pw (m + 1) 0 (y + 1) = Pw m 0 y + Pw m 0 (y + 2) := rfl

theorem A_step (k J m x : Nat) : A k J (m + 1) (x + 1) = A k J m x + A k J m (x + 2) := by
  unfold A
  rw [← sN_add]
  exact sN_congr _ _ (fun j => by
    rw [show x + 1 + j * (k + k + 4) = (x + j * (k + k + 4)) + 1 by lib_nat, Pw_succ0,
      show x + j * (k + k + 4) + 2 = x + 2 + j * (k + k + 4) by lib_nat]) J

theorem dl0_succ (y : Nat) : dl 0 (y + 1) = 0 := rfl

theorem A_base0 (k J x : Nat) : A k (J + 1) 0 x = dl 0 x := by
  unfold A
  rw [sN_front, sN_zero _ J (fun j _ => by
    show dl 0 (x + (j + 1) * (k + k + 4)) = 0
    rw [show x + (j + 1) * (k + k + 4) = (x + j * (k + k + 4) + k + k + 3) + 1 by lib_nat]; rfl),
    Nat.add_zero]
  show dl 0 (x + 0 * (k + k + 4)) = dl 0 x
  rw [show x + 0 * (k + k + 4) = x by lib_nat]

theorem A_bottom (k m : Nat) : ∀ J,
    A k (J + 1) (m + 1) 0 + Pw m 0 (k + k + 3 + J * (k + k + 4)) = A k (J + 1) m 1 + A k (J + 1) m (k + k + 3)
  | 0 => by
    show 0 + Pw (m + 1) 0 (0 + 0 * (k + k + 4)) + Pw m 0 (k + k + 3 + 0 * (k + k + 4))
      = 0 + Pw m 0 (1 + 0 * (k + k + 4)) + (0 + Pw m 0 (k + k + 3 + 0 * (k + k + 4)))
    rw [show 0 + 0 * (k + k + 4) = 0 by lib_nat, show 1 + 0 * (k + k + 4) = 1 by lib_nat]
    show 0 + Pw m 0 1 + Pw m 0 (k + k + 3 + 0 * (k + k + 4)) = 0 + Pw m 0 1 + (0 + Pw m 0 (k + k + 3 + 0 * (k + k + 4)))
    generalize Pw m 0 1 = a; generalize Pw m 0 (k + k + 3 + 0 * (k + k + 4)) = b
    lib_nat
  | J + 1 => by
    have ih := A_bottom k m J
    unfold A at ih ⊢
    show sN (fun j => Pw (m + 1) 0 (0 + j * (k + k + 4))) (J + 1) + Pw (m + 1) 0 (0 + (J + 1) * (k + k + 4))
        + Pw m 0 (k + k + 3 + (J + 1) * (k + k + 4))
      = (sN (fun j => Pw m 0 (1 + j * (k + k + 4))) (J + 1) + Pw m 0 (1 + (J + 1) * (k + k + 4)))
        + (sN (fun j => Pw m 0 (k + k + 3 + j * (k + k + 4))) (J + 1) + Pw m 0 (k + k + 3 + (J + 1) * (k + k + 4)))
    rw [show 0 + (J + 1) * (k + k + 4) = (k + k + 3 + J * (k + k + 4)) + 1 by lib_nat, Pw_succ0,
      show k + k + 3 + J * (k + k + 4) + 2 = 1 + (J + 1) * (k + k + 4) by lib_nat]
    generalize sN (fun j => Pw (m + 1) 0 (0 + j * (k + k + 4))) (J + 1) = a at ih ⊢
    generalize Pw m 0 (k + k + 3 + J * (k + k + 4)) = b at ih ⊢
    generalize sN (fun j => Pw m 0 (1 + j * (k + k + 4))) (J + 1) = c at ih ⊢
    generalize sN (fun j => Pw m 0 (k + k + 3 + j * (k + k + 4))) (J + 1) = d at ih ⊢
    generalize Pw m 0 (1 + (J + 1) * (k + k + 4)) = e
    generalize Pw m 0 (k + k + 3 + (J + 1) * (k + k + 4)) = f
    rw [show a + (b + e) + f = (a + b) + e + f by lib_nat, ih]
    lib_nat

theorem A_zero_start (k J x : Nat) (h : 0 < x) : A k J 0 x = 0 := by
  match J, x with
  | 0, _ => rfl
  | J + 1, x + 1 => rw [A_base0]; rfl

/-- **Images of the top wall: W_k(m, n) + Σ_(j<J) Pw(m, 0, r + jK) = Σ_(j<J) Pw(m, 0, n + jK) for m + 2 ≤ JK.** -/
theorem level_images (k J : Nat) : ∀ m n r, n + r = k + k + 2 → n ≤ k + 1 → m + 2 ≤ J * (k + k + 4) →
    W k m n + A k J m r = A k J m n
  | 0, n, r, hs, hn, hJ => by
    match J with
    | 0 => exact absurd hJ (by show ¬ (0 + 2 ≤ 0 * (k + k + 4)); rw [Nat.zero_mul]; exact Nat.not_succ_le_zero _)
    | J + 1 =>
      rw [W_zero_eq, A_base0, A_base0]
      match r with
      | 0 => exact (no_r0 k n hs hn).elim
      | r + 1 => rfl
  | m + 1, n, r, hs, hn, hJ => by
    have hJ' : m + 2 ≤ J * (k + k + 4) := Nat.le_of_succ_le hJ
    match Nat.lt_or_ge n (k + 1) with
    | Or.inr hge =>
      have e : n = k + 1 := Nat.le_antisymm hn hge
      subst e
      have er : r = k + 1 := add_cancel_l (k + 1) r (k + 1) (hs.trans (by lib_nat))
      subst er
      rw [W_top k (m + 1) (k + 1) (Nat.lt_succ_self k), Nat.zero_add]
    | Or.inl hlt =>
      match n with
      | 0 =>
        have er : r = k + k + 1 + 1 := (Nat.zero_add r).symm.trans hs
        subst er
        match J with
        | 0 => exact absurd hJ (by show ¬ (m + 1 + 2 ≤ 0 * (k + k + 4)); rw [Nat.zero_mul]; exact Nat.not_succ_le_zero _)
        | J + 1 =>
          have ih := level_images k (J + 1) m 1 (k + k + 1) (by lib_nat) (Nat.succ_le_succ (Nat.zero_le _)) hJ'
          have hb := A_bottom k m J
          rw [Pw_far m 0 (k + k + 3 + J * (k + k + 4)) (by
              rw [Nat.zero_add]
              have h3 : m + 1 + 2 ≤ J * (k + k + 4) + (k + k + 4) := by
                rw [show J * (k + k + 4) + (k + k + 4) = (J + 1) * (k + k + 4) by lib_nat]; exact hJ
              have h4 : m + 1 + 2 ≤ (k + k + 3 + J * (k + k + 4)) + 1 := Nat.le_trans h3 (Nat.le_of_eq (by lib_nat))
              exact Nat.le_of_succ_le (Nat.le_of_succ_le_succ h4)), Nat.add_zero] at hb
          rw [W_succ0, show k + k + 1 + 1 = (k + k + 1) + 1 by rfl, A_step, hb, ← ih]
          show W k m 1 + (A k (J + 1) m (k + k + 1) + A k (J + 1) m (k + k + 1 + 2))
            = W k m 1 + A k (J + 1) m (k + k + 1) + A k (J + 1) m (k + k + 3)
          exact (Nat.add_assoc _ _ _).symm
      | n + 1 =>
        have hn1 : n + 1 ≤ k := Nat.le_of_succ_le_succ hlt
        match r with
        | 0 => exact (no_r0 k (n + 1) hs hn).elim
        | r + 1 =>
          rw [W_succ k m n hn1, A_step, A_step]
          have h1 := level_images k J m n (r + 2) (by rw [← hs]; lib_nat) (Nat.le_succ_of_le (Nat.le_of_succ_le hn1)) hJ'
          have h2 := level_images k J m (n + 2) r (by rw [← hs]; lib_nat) (Nat.succ_le_succ hn1) hJ'
          rw [← h1, ← h2]
          generalize W k m n = a; generalize W k m (n + 2) = b; generalize A k J m r = c; generalize A k J m (r + 2) = d
          lib_nat

/-- **Exact for every m: take J = m + 1 images.** -/
theorem level_exact (k m n r : Nat) (hs : n + r = k + k + 2) (hn : n ≤ k + 1) :
    W k m n + A k (m + 1) m r = A k (m + 1) m n :=
  level_images k (m + 1) m n r hs hn (by
    rw [show (m + 1) * (k + k + 4) = m + 2 + (m * (k + k + 3) + k + k + 2) by lib_nat]; exact Nat.le_add_right _ _)

/-- **Spot checks.** -/
theorem limg_check : W 1 8 0 + A 1 9 8 4 = A 1 9 8 0 ∧ W 1 8 0 = 1 ∧ W 2 9 1 + A 2 10 9 5 = A 2 10 9 1 := by decide

end LibSU2LevelImg

#print axioms LibSU2LevelImg.A_step
#print axioms LibSU2LevelImg.A_base0
#print axioms LibSU2LevelImg.A_bottom
#print axioms LibSU2LevelImg.level_images
#print axioms LibSU2LevelImg.level_exact
#print axioms LibSU2LevelImg.limg_check

#print axioms LibSU2LevelImg.Pw_succ0
#print axioms LibSU2LevelImg.dl0_succ
#print axioms LibSU2LevelImg.A_zero_start
