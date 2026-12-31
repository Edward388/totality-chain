/-
  lib/SU2LevelStart.lean — T46 shared library: level-k walks with an arbitrary start i ≤ k (lib/SU2Walks is i = 0),
  for every length, by images of the top wall; the half-line walks Pw are those of lib/SU2PathCK.
    V k i m n      walks of length m from i to n on the path graph {0, ..., k}
    V_zero_start   V k 0 m n = W k m n
    V_top          i ≤ k < n  ->  V k i m n = 0
    B k i J m x    Σ_(j<J) Pw(m, i, x + jK),  K = 2k + 4
    B_step, B_base, B_far, B_bottom    recursion, start and bottom boundary of B
    start_images   i ≤ k, n + r = 2k + 2, n ≤ k + 1, i + m + 2 ≤ JK  ->  V k i m n + B(r) = B(n)
    start_exact    the same for every m with J = i + m + 1
    start_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelImg

namespace LibSU2LevelStart
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2LevelRefl

/-- Walks of length m from i to n on the path graph {0, ..., k}. -/
def V (k i : Nat) : Nat → Nat → Nat
  | 0 => fun n => dl i n
  | m + 1 => fun n => mask k n (gs (V k i m) n)

theorem mask_t (k n x : Nat) (h : n ≤ k) : mask k n x = x := by
  show (match Nat.ble n k with | true => x | false => 0) = x
  rw [ble_t n k h]

theorem mask_f (k n x : Nat) (h : k < n) : mask k n x = 0 := by
  show (match Nat.ble n k with | true => x | false => 0) = 0
  rw [ble_f n k h]

/-- **One step inside the strip.** -/
theorem V_succ (k i m n : Nat) (h : n ≤ k) : V k i (m + 1) n = gs (V k i m) n := mask_t k n _ h

theorem V_top (k i : Nat) (hi : i ≤ k) : ∀ m n, k < n → V k i m n = 0
  | 0, n, h => by
    show (bif Nat.beq i n then 1 else 0) = 0
    rw [beq_lt i n (Nat.lt_of_le_of_lt hi h)]; rfl
  | _ + 1, n, h => mask_f k n _ h

/-- **Start 0 is the walk count W of lib/SU2Walks.** -/
theorem V_zero_start (k : Nat) : ∀ m n, V k 0 m n = W k m n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => V_zero_start k m 1
  | m + 1, n + 1 => by
    show mask k (n + 1) (V k 0 m n + V k 0 m (n + 2)) = mask k (n + 1) (W k m n + W k m (n + 2))
    rw [V_zero_start k m n, V_zero_start k m (n + 2)]

/-- Σ_(j<J) Pw(m, i, x + j (2k + 4)). -/
def B (k i J m x : Nat) : Nat := sN (fun j => Pw m i (x + j * (k + k + 4))) J

theorem Pw_up (m i y : Nat) : Pw (m + 1) i (y + 1) = Pw m i y + Pw m i (y + 2) := rfl

theorem B_step (k i J m x : Nat) : B k i J (m + 1) (x + 1) = B k i J m x + B k i J m (x + 2) := by
  unfold B
  rw [← sN_add]
  exact sN_congr _ _ (fun j => by
    rw [show x + 1 + j * (k + k + 4) = (x + j * (k + k + 4)) + 1 by lib_nat, Pw_up,
      show x + j * (k + k + 4) + 2 = x + 2 + j * (k + k + 4) by lib_nat]) J

/-- **Beyond the reach of the start all images vanish.** -/
theorem B_far (k i J m x : Nat) (h : i + m < x) : B k i J m x = 0 :=
  sN_zero _ J (fun _ _ => Pw_far m i _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))

theorem B_base (k i J x : Nat) (hi : i ≤ k) : B k i (J + 1) 0 x = dl i x := by
  unfold B
  rw [sN_front, sN_zero _ J (fun j _ => Pw_far 0 i _ (by
      show i + 1 ≤ x + (j + 1) * (k + k + 4)
      rw [show x + (j + 1) * (k + k + 4) = (k + 1) + (x + j * (k + k + 4) + k + 3) by lib_nat]
      exact Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_add_right _ _))), Nat.add_zero]
  show dl i (x + 0 * (k + k + 4)) = dl i x
  rw [show x + 0 * (k + k + 4) = x by lib_nat]

theorem B_bottom (k i m : Nat) : ∀ J,
    B k i (J + 1) (m + 1) 0 + Pw m i (k + k + 3 + J * (k + k + 4))
      = B k i (J + 1) m 1 + B k i (J + 1) m (k + k + 3)
  | 0 => by
    show 0 + Pw (m + 1) i (0 + 0 * (k + k + 4)) + Pw m i (k + k + 3 + 0 * (k + k + 4))
      = 0 + Pw m i (1 + 0 * (k + k + 4)) + (0 + Pw m i (k + k + 3 + 0 * (k + k + 4)))
    rw [show 0 + 0 * (k + k + 4) = 0 by lib_nat, show 1 + 0 * (k + k + 4) = 1 by lib_nat]
    show 0 + Pw m i 1 + Pw m i (k + k + 3 + 0 * (k + k + 4)) = _
    generalize Pw m i 1 = a; generalize Pw m i (k + k + 3 + 0 * (k + k + 4)) = b
    lib_nat
  | J + 1 => by
    have ih := B_bottom k i m J
    unfold B at ih ⊢
    show sN (fun j => Pw (m + 1) i (0 + j * (k + k + 4))) (J + 1) + Pw (m + 1) i (0 + (J + 1) * (k + k + 4))
        + Pw m i (k + k + 3 + (J + 1) * (k + k + 4))
      = (sN (fun j => Pw m i (1 + j * (k + k + 4))) (J + 1) + Pw m i (1 + (J + 1) * (k + k + 4)))
        + (sN (fun j => Pw m i (k + k + 3 + j * (k + k + 4))) (J + 1) + Pw m i (k + k + 3 + (J + 1) * (k + k + 4)))
    rw [show 0 + (J + 1) * (k + k + 4) = (k + k + 3 + J * (k + k + 4)) + 1 by lib_nat, Pw_up,
      show k + k + 3 + J * (k + k + 4) + 2 = 1 + (J + 1) * (k + k + 4) by lib_nat]
    generalize sN (fun j => Pw (m + 1) i (0 + j * (k + k + 4))) (J + 1) = a at ih ⊢
    generalize Pw m i (k + k + 3 + J * (k + k + 4)) = b at ih ⊢
    generalize sN (fun j => Pw m i (1 + j * (k + k + 4))) (J + 1) = c at ih ⊢
    generalize sN (fun j => Pw m i (k + k + 3 + j * (k + k + 4))) (J + 1) = d at ih ⊢
    generalize Pw m i (1 + (J + 1) * (k + k + 4)) = e
    generalize Pw m i (k + k + 3 + (J + 1) * (k + k + 4)) = f
    rw [show a + (b + e) + f = (a + b) + e + f by lib_nat, ih]
    lib_nat

/-- The reflected end point lies above the strip. -/
theorem r_ge (k n r : Nat) (hs : n + r = k + k + 2) (hn : n ≤ k + 1) : k + 1 ≤ r := by
  match Nat.le.dest hn with
  | ⟨d, hd⟩ =>
    have e : r = k + 1 + d := add_cancel_l n r (k + 1 + d) (by
      rw [hs, show n + (k + 1 + d) = n + d + (k + 1) by lib_nat, hd]; lib_nat)
    rw [e]; exact Nat.le_add_right _ _

theorem no_J0 (k a : Nat) (h : a + 2 ≤ 0 * (k + k + 4)) : False := by
  rw [Nat.zero_mul] at h; exact Nat.not_succ_le_zero _ h

/-- **Images of the top wall, start i.** -/
theorem start_images (k i J : Nat) (hi : i ≤ k) : ∀ m n r, n + r = k + k + 2 → n ≤ k + 1 →
    i + m + 2 ≤ J * (k + k + 4) → V k i m n + B k i J m r = B k i J m n
  | 0, n, r, hs, hn, hJ => by
    match J with
    | 0 => exact (no_J0 k _ hJ).elim
    | J + 1 =>
      rw [B_far k i (J + 1) 0 r (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi) (r_ge k n r hs hn)), B_base k i J n hi]
      rfl
  | m + 1, n, r, hs, hn, hJ => by
    have hJ' : i + m + 2 ≤ J * (k + k + 4) := Nat.le_of_succ_le hJ
    match Nat.lt_or_ge n (k + 1) with
    | Or.inr hge =>
      have e : n = k + 1 := Nat.le_antisymm hn hge
      subst e
      have er : r = k + 1 := add_cancel_l (k + 1) r (k + 1) (hs.trans (by lib_nat))
      subst er
      rw [V_top k i hi (m + 1) (k + 1) (Nat.lt_succ_self k), Nat.zero_add]
    | Or.inl hlt =>
      rw [V_succ k i m n (Nat.le_of_lt_succ hlt)]
      match n with
      | 0 =>
        have er : r = k + k + 1 + 1 := (Nat.zero_add r).symm.trans hs
        subst er
        match J with
        | 0 => exact (no_J0 k _ hJ).elim
        | J + 1 =>
          have ih := start_images k i (J + 1) hi m 1 (k + k + 1) (by lib_nat) (Nat.succ_le_succ (Nat.zero_le _)) hJ'
          have hb := B_bottom k i m J
          rw [Pw_far m i (k + k + 3 + J * (k + k + 4)) (by
              have h3 : i + m + 2 + 1 ≤ (k + k + 3 + J * (k + k + 4)) + 1 := Nat.le_trans hJ (Nat.le_of_eq (by lib_nat))
              exact Nat.le_of_succ_le (Nat.le_of_succ_le_succ h3)), Nat.add_zero] at hb
          rw [B_step, hb, ← ih]
          show V k i m 1 + (B k i (J + 1) m (k + k + 1) + B k i (J + 1) m (k + k + 1 + 2))
            = V k i m 1 + B k i (J + 1) m (k + k + 1) + B k i (J + 1) m (k + k + 3)
          exact (Nat.add_assoc _ _ _).symm
      | n + 1 =>
        have hn1 : n + 1 ≤ k := Nat.le_of_succ_le_succ hlt
        match r with
        | 0 => exact (no_r0 k (n + 1) hs hn).elim
        | r + 1 =>
          rw [B_step, B_step]
          have h1 := start_images k i J hi m n (r + 2) (by rw [← hs]; lib_nat) (Nat.le_succ_of_le (Nat.le_of_succ_le hn1)) hJ'
          have h2 := start_images k i J hi m (n + 2) r (by rw [← hs]; lib_nat) (Nat.succ_le_succ hn1) hJ'
          rw [← h1, ← h2]
          show V k i m n + V k i m (n + 2) + _ = _
          generalize V k i m n = a; generalize V k i m (n + 2) = b; generalize B k i J m r = c; generalize B k i J m (r + 2) = d
          lib_nat

/-- **Every length: take J = i + m + 1 images.** -/
theorem start_exact (k i m n r : Nat) (hi : i ≤ k) (hs : n + r = k + k + 2) (hn : n ≤ k + 1) :
    V k i m n + B k i (i + m + 1) m r = B k i (i + m + 1) m n :=
  start_images k i (i + m + 1) hi m n r hs hn (by
    generalize i + m = a
    rw [show (a + 1) * (k + k + 4) = a + 2 + (a * (k + k + 3) + k + k + 2) by lib_nat]; exact Nat.le_add_right _ _)

/-- **Spot checks.** -/
theorem start_check : V 2 1 5 0 = 4 ∧ V 2 1 5 2 = 4 ∧ V 3 1 4 1 = 5 ∧ V 3 2 4 2 = 5 ∧ V 2 0 6 0 = W 2 6 0 ∧
    V 2 1 5 2 + B 2 1 7 5 4 = B 2 1 7 5 2 := by decide

end LibSU2LevelStart

#print axioms LibSU2LevelStart.V_succ
#print axioms LibSU2LevelStart.V_top
#print axioms LibSU2LevelStart.V_zero_start
#print axioms LibSU2LevelStart.B_step
#print axioms LibSU2LevelStart.B_far
#print axioms LibSU2LevelStart.B_base
#print axioms LibSU2LevelStart.B_bottom
#print axioms LibSU2LevelStart.r_ge
#print axioms LibSU2LevelStart.start_images
#print axioms LibSU2LevelStart.start_exact
#print axioms LibSU2LevelStart.start_check

#print axioms LibSU2LevelStart.mask_t
#print axioms LibSU2LevelStart.mask_f
#print axioms LibSU2LevelStart.Pw_up
#print axioms LibSU2LevelStart.no_J0
