/-
  lib/SU2LevelCG.lean — T46 shared library: fusion coefficients of SU(2) and SU(2) at level k as natural numbers, and
  the level-k walks as their combinations.
    cg i j n        cg 0 j n = [j = n], cg (i+1) 0 n = [i+1 = n], cg (i+1) (j+1) n = cg i j n + [i+j+2 = n]
    cg_wave         Σ over neighbours of j = Σ over neighbours of n
    cg_far_n, cg_far_j, cg_odd   cg = 0 outside the triangle and for odd i + j + n
    cg_one, cg_full cg (b+c) (a+c) (a+b) = 1;  i, j, n ≤ k, i + j + n = 2k  ->  cg i j n = 1
    fus k i j n     cg i j n when i + j + n ≤ 2k, else 0
    fus_wave        i, j, n ≤ k: the same neighbour identity for fus
    adjoint         the neighbour sum on {0, ..., k} is self-adjoint on functions vanishing at k + 1
    V_fus           i, n ≤ k  ->  V k i m n = Σ_(j≤k) W k m j fus k i j n
    cg_check        spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelLeak
import lib.SU2CGSupp

namespace LibSU2LevelCG
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2LevelRefl LibSU2LevelMoments
  LibSU2LevelStart LibSU2LevelSym

/-- Multiplicity of chi_n in chi_i chi_j. -/
def cg : Nat → Nat → Nat → Nat
  | 0 => fun j n => dl j n
  | i + 1 => fun j => match j with
    | 0 => fun n => dl (i + 1) n
    | j + 1 => fun n => cg i j n + dl (i + j + 2) n

theorem cg_s (i j n : Nat) : cg (i + 1) (j + 1) n = cg i j n + dl (i + j + 2) n := rfl

theorem cg_0 : ∀ i n, cg i 0 n = dl i n
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem gs_add (f g : Nat → Nat) : ∀ n, gs (fun x => f x + g x) n = gs f n + gs g n
  | 0 => rfl
  | n + 1 => by
    show f n + g n + (f (n + 2) + g (n + 2)) = f n + f (n + 2) + (g n + g (n + 2))
    generalize f n = a; generalize g n = b; generalize f (n + 2) = c; generalize g (n + 2) = d; lib_nat

/-- The neighbour sum of a delta. -/
theorem gs_dl (a n : Nat) : gs (dl (a + 1)) n = dl a n + dl (a + 2) n := fs0 (a + 1) n

/-- **Neighbours of j against neighbours of n.** -/
theorem cg_wave : ∀ i j n, gs (fun j' => cg i j' n) j = gs (cg i j) n
  | 0, j, n => (fs0 j n).symm
  | i + 1, 0, n => by
    show cg i 0 n + dl (i + 2) n = gs (dl (i + 1)) n
    rw [gs_dl, cg_0]
  | i + 1, j + 1, n => by
    have ih := cg_wave i j n
    have e : gs (cg (i + 1) (j + 1)) n = gs (cg i j) n + gs (dl (i + j + 1 + 1)) n := gs_add (cg i j) (dl (i + j + 2)) n
    rw [e, gs_dl, ← ih]
    match j with
    | 0 =>
      show dl (i + 1) n + (cg i 1 n + dl (i + 3) n) = cg i 1 n + (dl (i + 1) n + dl (i + 3) n)
      generalize dl (i + 1) n = a; generalize cg i 1 n = b; generalize dl (i + 3) n = c; lib_nat
    | p + 1 =>
      show cg i p n + dl (i + p + 2) n + (cg i (p + 2) n + dl (i + p + 4) n)
        = cg i p n + cg i (p + 2) n + (dl (i + p + 2) n + dl (i + p + 4) n)
      generalize cg i p n = a; generalize dl (i + p + 2) n = b; generalize cg i (p + 2) n = c
      generalize dl (i + p + 4) n = d; lib_nat

theorem dl_lt (a b : Nat) (h : a < b) : dl a b = 0 := by
  show (bif Nat.beq a b then 1 else 0) = 0; rw [beq_lt a b h]; rfl

theorem dl_gt (a b : Nat) (h : b < a) : dl a b = 0 := by
  show (bif Nat.beq a b then 1 else 0) = 0; rw [beq_gt a b h]; rfl

theorem dl_self (a : Nat) : dl a a = 1 := by
  show (bif Nat.beq a a then 1 else 0) = 1; rw [beq_self]; rfl

theorem dl_ne (a b : Nat) (h : a ≠ b) : dl a b = 0 := by
  match Nat.lt_or_ge a b with
  | Or.inl h1 => exact dl_lt a b h1
  | Or.inr h1 =>
    match Nat.lt_or_ge b a with
    | Or.inl h2 => exact dl_gt a b h2
    | Or.inr h2 => exact absurd (Nat.le_antisymm h2 h1) h

theorem ss (i j : Nat) : i + 1 + (j + 1) = i + j + 2 := by lib_nat

theorem cg_far_n : ∀ i j n, i + j < n → cg i j n = 0
  | 0, j, n, h => dl_lt j n (by rw [Nat.zero_add] at h; exact h)
  | i + 1, 0, n, h => dl_lt (i + 1) n h
  | i + 1, j + 1, n, h => by
    rw [ss] at h
    rw [cg_s, cg_far_n i j n (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)), dl_lt _ _ h]

theorem cg_far_j : ∀ i j n, i + n < j → cg i j n = 0
  | 0, j, n, h => dl_gt j n (by rw [Nat.zero_add] at h; exact h)
  | i + 1, 0, n, h => absurd h (Nat.not_lt_zero _)
  | i + 1, j + 1, n, h => by
    have h' : i + n < j := Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_of_eq (show i + n + 1 = i + 1 + n by lib_nat)) h)
    rw [cg_s, cg_far_j i j n h', dl_gt _ _ (Nat.lt_of_le_of_lt (Nat.le_add_left n i)
      (Nat.lt_of_lt_of_le h' (Nat.le.intro (k := i + 2) (by lib_nat))))]

theorem ne_odd (a b r : Nat) (h : a + b = r + r + 1) : a ≠ b := fun e => by
  subst e; exact LibSU2CGSupp.odd_ne_even r a h.symm

/-- **Parity.** -/
theorem cg_odd : ∀ i j n r, i + j + n = r + r + 1 → cg i j n = 0
  | 0, j, n, r, h => dl_ne j n (ne_odd j n r (by rw [Nat.zero_add] at h; exact h))
  | i + 1, 0, n, r, h => dl_ne (i + 1) n (ne_odd (i + 1) n r h)
  | i + 1, j + 1, n, r, h => by
    rw [ss] at h
    rw [cg_s, dl_ne _ _ (ne_odd _ n r h), Nat.add_zero]
    match r with
    | 0 =>
      have h' : i + j + n + 1 + 1 = 0 + 1 := (show i + j + n + 1 + 1 = i + j + 2 + n by lib_nat).trans h
      exact absurd (Nat.succ.inj h') (fun e => nomatch e)
    | r + 1 =>
      exact cg_odd i j n r (Nat.succ.inj (Nat.succ.inj
        ((show i + j + n + 1 + 1 = i + j + 2 + n by lib_nat).trans (h.trans (by lib_nat)))))

theorem cg_top : ∀ b a, cg b a (a + b) = 1
  | 0, a => dl_self a
  | b + 1, 0 => by show dl (b + 1) (0 + (b + 1)) = 1; rw [Nat.zero_add]; exact dl_self _
  | b + 1, a + 1 => by
    rw [cg_s, show a + 1 + (b + 1) = b + a + 2 by lib_nat, dl_self, cg_far_n b a _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]

/-- **Inside the triangle with even sum the multiplicity is 1.** -/
theorem cg_one (a b : Nat) : ∀ c, cg (b + c) (a + c) (a + b) = 1
  | 0 => cg_top b a
  | c + 1 => by
    show cg (b + c + 1) (a + c + 1) (a + b) = 1
    rw [cg_s, cg_one a b c, dl_gt _ _ (by
      show a + b + 1 ≤ b + c + (a + c) + 2
      exact Nat.le.intro (k := c + c + 1) (by lib_nat))]

theorem cg_full (k i j n : Nat) (hi : i ≤ k) (hj : j ≤ k) (hn : n ≤ k) (h : i + j + n = k + k) : cg i j n = 1 := by
  match Nat.le.dest hi, Nat.le.dest hj, Nat.le.dest hn with
  | ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩ =>
    have s : a + b + c = k := add_cancel_l (k + k) _ _ (by
      rw [← h, show i + j + n + (a + b + c) = (i + a) + (j + b) + (n + c) by lib_nat, ha, hb, hc, h])
    have ei : i = b + c := add_cancel_l a i (b + c) (by rw [Nat.add_comm a i, ha, ← s]; lib_nat)
    have ej : j = a + c := add_cancel_l b j (a + c) (by rw [Nat.add_comm b j, hb, ← s]; lib_nat)
    have en : n = a + b := add_cancel_l c n (a + b) (by rw [Nat.add_comm c n, hc, ← s]; lib_nat)
    rw [ei, ej, en]; exact cg_one a b c

/-- Multiplicity of chi_n in the level-k fusion of chi_i and chi_j. -/
def fus (k i j n : Nat) : Nat := mask (k + k) (i + j + n) (cg i j n)

theorem fus_in (k i j n : Nat) (h : i + j + n ≤ k + k) : fus k i j n = cg i j n := mask_t _ _ _ h
theorem fus_out (k i j n : Nat) (h : k + k < i + j + n) : fus k i j n = 0 := mask_f _ _ _ h
theorem fus_of_zero (k i j n : Nat) (h : cg i j n = 0) : fus k i j n = 0 := by
  unfold fus; rw [h]; exact mask_0 _ _

theorem succ_sum {a k : Nat} (h : a + (k + 1) ≤ k + k) : a < k :=
  Nat.lt_of_add_lt_add_right (n := k) (Nat.lt_of_lt_of_le (by
    show a + k + 1 ≤ a + (k + 1); exact Nat.le_refl _) h)

/-- **Wall n = k + 1.** -/
theorem fus_wall_n (k i j : Nat) : fus k i j (k + 1) = 0 := by
  match Nat.lt_or_ge (k + k) (i + j + (k + 1)) with
  | Or.inl h => exact fus_out k i j _ h
  | Or.inr h => exact fus_of_zero k i j _ (cg_far_n i j _ (Nat.lt_succ_of_lt (succ_sum h)))

/-- **Wall j = k + 1.** -/
theorem fus_wall_j (k i n : Nat) : fus k i (k + 1) n = 0 := by
  match Nat.lt_or_ge (k + k) (i + (k + 1) + n) with
  | Or.inl h => exact fus_out k i _ n h
  | Or.inr h =>
    rw [show i + (k + 1) + n = i + n + (k + 1) by lib_nat] at h
    exact fus_of_zero k i _ n (cg_far_j i _ n (Nat.lt_succ_of_lt (succ_sum h)))

/-- The low terms on the truncation boundary vanish by parity unless the sum is exactly 2k. -/
theorem low_cases (k s : Nat) (h : k + k < s + 2) : k + k < s ∨ s = k + k ∨ ∃ r, s = r + r + 1 := by
  match Nat.lt_or_ge (k + k) s with
  | Or.inl h1 => exact Or.inl h1
  | Or.inr h1 =>
    match Nat.lt_or_ge s (k + k) with
    | Or.inr h2 => exact Or.inr (Or.inl (Nat.le_antisymm h1 h2))
    | Or.inl h2 =>
      have e : s + 1 = k + k := Nat.le_antisymm h2 (Nat.le_of_lt_succ h)
      match k with
      | 0 => exact nomatch e
      | r + 1 => exact Or.inr (Or.inr ⟨r, Nat.succ.inj (e.trans (by lib_nat))⟩)

/-- A low term whose sum s = i + p is not full and whose other terms are cut. -/
theorem low_zero (k i p : Nat) (hi : i ≤ k) (hp : p + 1 ≤ k) (h : k + k < i + p + 2) : ∃ r, i + p = r + r + 1 := by
  have b : i + p + 1 ≤ k + k := by
    show i + (p + 1) ≤ k + k; exact Nat.add_le_add hi hp
  match low_cases k (i + p) h with
  | Or.inl h1 => exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_of_succ_le b)) (Nat.lt_irrefl _)
  | Or.inr (Or.inl h1) => exact absurd (h1 ▸ b) (Nat.not_succ_le_self _)
  | Or.inr (Or.inr h1) => exact h1

/-- **Neighbours of j against neighbours of n at level k.** -/
theorem fus_wave (k i : Nat) (hi : i ≤ k) : ∀ j n, j ≤ k → n ≤ k → gs (fun j' => fus k i j' n) j = gs (fus k i j) n
  | 0, 0, _, _ => by
    show mask (k + k) (i + 1) (cg i 1 0) = mask (k + k) (i + 1) (cg i 0 1)
    rw [show cg i 1 0 = cg i 0 1 from cg_wave i 0 0]
  | 0, p + 1, _, hp => by
    have w : cg i 1 (p + 1) = cg i 0 p + cg i 0 (p + 2) := cg_wave i 0 (p + 1)
    show fus k i 1 (p + 1) = fus k i 0 p + fus k i 0 (p + 2)
    have e1 : i + 1 + (p + 1) = i + p + 2 := by lib_nat
    match Nat.lt_or_ge (k + k) (i + p + 2) with
    | Or.inr h =>
      rw [fus_in k i 1 (p + 1) (by rw [e1]; exact h), fus_in k i 0 p (Nat.le_of_succ_le (Nat.le_of_succ_le h)),
        fus_in k i 0 (p + 2) h]; exact w
    | Or.inl h =>
      match low_zero k i p hi hp h with
      | ⟨r, hr⟩ =>
        rw [fus_out k i 1 (p + 1) (by rw [e1]; exact h), fus_out k i 0 (p + 2) h,
          fus_of_zero k i 0 p (cg_odd i 0 p r hr)]
  | q + 1, 0, hq, _ => by
    have w : cg i q 0 + cg i (q + 2) 0 = cg i (q + 1) 1 := cg_wave i (q + 1) 0
    show fus k i q 0 + fus k i (q + 2) 0 = fus k i (q + 1) 1
    match Nat.lt_or_ge (k + k) (i + q + 2) with
    | Or.inr h =>
      rw [fus_in k i q 0 (Nat.le_of_succ_le (Nat.le_of_succ_le h)), fus_in k i (q + 2) 0 h, fus_in k i (q + 1) 1 h]; exact w
    | Or.inl h =>
      match low_zero k i q hi hq h with
      | ⟨r, hr⟩ =>
        rw [fus_out k i (q + 2) 0 h, fus_out k i (q + 1) 1 h, fus_of_zero k i q 0 (cg_odd i q 0 r hr)]
  | q + 1, p + 1, hq, hp => by
    have w : cg i q (p + 1) + cg i (q + 2) (p + 1) = cg i (q + 1) p + cg i (q + 1) (p + 2) := cg_wave i (q + 1) (p + 1)
    show fus k i q (p + 1) + fus k i (q + 2) (p + 1) = fus k i (q + 1) p + fus k i (q + 1) (p + 2)
    have e1 : i + q + (p + 1) = i + q + p + 1 := rfl
    have e2 : i + (q + 2) + (p + 1) = i + q + p + 1 + 2 := by lib_nat
    have e3 : i + (q + 1) + p = i + q + p + 1 := by lib_nat
    have e4 : i + (q + 1) + (p + 2) = i + q + p + 1 + 2 := by lib_nat
    match Nat.lt_or_ge (k + k) (i + q + p + 1 + 2) with
    | Or.inr h =>
      have h' : i + q + p + 1 ≤ k + k := Nat.le_of_succ_le (Nat.le_of_succ_le h)
      rw [fus_in k i q (p + 1) h', fus_in k i (q + 2) (p + 1) (by rw [e2]; exact h), fus_in k i (q + 1) p (by rw [e3]; exact h'),
        fus_in k i (q + 1) (p + 2) (by rw [e4]; exact h)]; exact w
    | Or.inl h =>
      rw [fus_out k i (q + 2) (p + 1) (by rw [e2]; exact h), fus_out k i (q + 1) (p + 2) (by rw [e4]; exact h)]
      match low_cases k (i + q + p + 1) h with
      | Or.inl h1 => rw [fus_out k i q (p + 1) h1, fus_out k i (q + 1) p (by rw [e3]; exact h1)]
      | Or.inr (Or.inl h1) =>
        rw [fus_in k i q (p + 1) (Nat.le_of_eq h1), fus_in k i (q + 1) p (by rw [e3]; exact Nat.le_of_eq h1),
          cg_full k i q (p + 1) hi (Nat.le_of_succ_le hq) hp h1,
          cg_full k i (q + 1) p hi hq (Nat.le_of_succ_le hp) (e3.trans h1)]
      | Or.inr (Or.inr ⟨r, hr⟩) =>
        rw [fus_of_zero k i q (p + 1) (cg_odd i q (p + 1) r hr), fus_of_zero k i (q + 1) p (cg_odd i (q + 1) p r (e3.trans hr))]

/-- **Self-adjointness of the neighbour sum on the strip.** -/
theorem adjoint (f g : Nat → Nat) (k : Nat) (hf : f (k + 1) = 0) (hg : g (k + 1) = 0) :
    sN (fun j => f j * gs g j) (k + 1) = sN (fun j => gs f j * g j) (k + 1) := by
  have a : sN (fun n => f n * g (n + 1)) (k + 1) = sN (fun n => f n * g (n + 1)) k := by
    show sN _ k + f k * g (k + 1) = _; rw [hg]; rfl
  have b : sN (fun n => g n * f (n + 1)) (k + 1) = sN (fun n => g n * f (n + 1)) k := by
    show sN _ k + g k * f (k + 1) = _; rw [hf]; rfl
  rw [edge f g k, a, sN_congr (fun j => gs f j * g j) (fun j => g j * gs f j) (fun _ => Nat.mul_comm _ _) (k + 1), edge g f k, b,
    sN_congr (fun n => f (n + 1) * g n) (fun n => g n * f (n + 1)) (fun _ => Nat.mul_comm _ _) k,
    sN_congr (fun n => g (n + 1) * f n) (fun n => f n * g (n + 1)) (fun _ => Nat.mul_comm _ _) k]
  exact Nat.add_comm _ _

theorem gs_congr_le (f g : Nat → Nat) : ∀ n, (∀ x, x ≤ n + 1 → f x = g x) → gs f n = gs g n
  | 0, h => h 1 (Nat.le_refl 1)
  | n + 1, h => by
    show f n + f (n + 2) = g n + g (n + 2)
    rw [h n (Nat.le_succ_of_le (Nat.le_succ n)), h (n + 2) (Nat.le_refl _)]

theorem V_fus' (k i : Nat) (hi : i ≤ k) : ∀ m n, n ≤ k + 1 →
    V k i m n = sN (fun j => W k m j * fus k i j n) (k + 1) := by
  have wall : ∀ m, sN (fun j => W k m j * fus k i j (k + 1)) (k + 1) = 0 := fun m =>
    sN_zero _ _ (fun j _ => by show W k m j * fus k i j (k + 1) = 0; rw [fus_wall_n]; rfl)
  intro m
  induction m with
  | zero =>
    intro n hn
    match Nat.lt_or_ge n (k + 1) with
    | Or.inr h => rw [Nat.le_antisymm hn h, wall, V_top k i hi 0 (k + 1) (Nat.lt_succ_self k)]
    | Or.inl h =>
      rw [sN_congr (fun j => W k 0 j * fus k i j n) (fun j => fus k i j n * dl j 0) (fun j => by
        show W k 0 j * fus k i j n = fus k i j n * dl j 0
        rw [W_zero_eq, dl_symm, Nat.mul_comm]), (sum_delta (fun j => fus k i j n) 0 k).1 (Nat.zero_le k)]
      show dl i n = fus k i 0 n
      rw [fus_in k i 0 n (Nat.add_le_add hi (Nat.le_of_lt_succ h)), cg_0]
  | succ m ih =>
    intro n hn
    match Nat.lt_or_ge n (k + 1) with
    | Or.inr h => rw [Nat.le_antisymm hn h, wall, V_top k i hi (m + 1) (k + 1) (Nat.lt_succ_self k)]
    | Or.inl h =>
      have hk : n ≤ k := Nat.le_of_lt_succ h
      rw [V_succ k i m n hk, gs_congr_le _ _ n (fun x hx => ih x (Nat.le_trans hx h)),
        gs_sN (fun j x => W k m j * fus k i j x) n (k + 1),
        sN_congr_lt _ (fun j => W k m j * gs (fun j' => fus k i j' n) j) (k + 1) (fun j hj => by
          rw [gs_mul, fus_wave k i hi j n (Nat.le_of_lt_succ hj) hk]),
        adjoint (W k m) (fun j' => fus k i j' n) k (W_top k m (k + 1) (Nat.lt_succ_self k)) (fus_wall_j k i n)]
      exact sN_congr_lt _ _ _ (fun j hj => by rw [W_gs k m j (Nat.le_of_lt_succ hj)])

/-- **Walks from i are walks from 0 fused with chi_i: V k i m n = Σ_(j≤k) W k m j fus k i j n.** -/
theorem V_fus (k i m n : Nat) (hi : i ≤ k) (hn : n ≤ k) : V k i m n = sN (fun j => W k m j * fus k i j n) (k + 1) :=
  V_fus' k i hi m n (Nat.le_succ_of_le hn)

/-- **Spot checks: the Ising and Fibonacci fusion rules and one walk count.** -/
theorem cg_check : fus 2 1 1 0 = 1 ∧ fus 2 1 1 2 = 1 ∧ fus 2 2 2 0 = 1 ∧ fus 2 2 2 2 = 0 ∧ fus 3 2 2 0 = 1 ∧ fus 3 2 2 2 = 1 ∧
    fus 3 2 2 4 = 0 ∧ cg 2 2 4 = 1 ∧ V 3 2 4 2 = sN (fun j => W 3 4 j * fus 3 2 j 2) 4 := by decide

end LibSU2LevelCG

#print axioms LibSU2LevelCG.cg_s
#print axioms LibSU2LevelCG.cg_0
#print axioms LibSU2LevelCG.gs_add
#print axioms LibSU2LevelCG.gs_dl
#print axioms LibSU2LevelCG.cg_wave
#print axioms LibSU2LevelCG.dl_lt
#print axioms LibSU2LevelCG.dl_gt
#print axioms LibSU2LevelCG.dl_self
#print axioms LibSU2LevelCG.dl_ne
#print axioms LibSU2LevelCG.ss
#print axioms LibSU2LevelCG.cg_far_n
#print axioms LibSU2LevelCG.cg_far_j
#print axioms LibSU2LevelCG.ne_odd
#print axioms LibSU2LevelCG.cg_odd
#print axioms LibSU2LevelCG.cg_top
#print axioms LibSU2LevelCG.cg_one
#print axioms LibSU2LevelCG.cg_full
#print axioms LibSU2LevelCG.fus_in
#print axioms LibSU2LevelCG.fus_out
#print axioms LibSU2LevelCG.fus_of_zero
#print axioms LibSU2LevelCG.succ_sum
#print axioms LibSU2LevelCG.fus_wall_n
#print axioms LibSU2LevelCG.fus_wall_j
#print axioms LibSU2LevelCG.low_cases
#print axioms LibSU2LevelCG.low_zero
#print axioms LibSU2LevelCG.fus_wave
#print axioms LibSU2LevelCG.adjoint
#print axioms LibSU2LevelCG.gs_congr_le
#print axioms LibSU2LevelCG.V_fus'
#print axioms LibSU2LevelCG.V_fus
#print axioms LibSU2LevelCG.cg_check
