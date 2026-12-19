/-
  lib/SU2LevelUpper.lean — T46 shared library: row sums of the handle matrix of SU(2) at level k and an upper bound for
  the genus g counts (lib/SU2LevelGreen, lib/SU2LevelLow).
    Tr            Tr i = Σ_(n≤i) Hd i i n  (level i);  Tr_step: Tr (i + 2) = Tr i + (i + 3);  Tr_le: 4 Tr i ≤ (i + 2)^2
    Hd_left       n ≤ i  ->  Hd (i + d) i n = (d + 1) Hd i i n
    row_val       Σ_(n≤i+d) Hd (i + d) i n + (i + 1)(d + 1) = (d + 1) Tr i + (i + 1) Tr d
    row_le        i ≤ k  ->  16 Σ_(n≤k) Hd k i n ≤ (k + 2)((k + 2)^2 + 4)
    Hp_le         i ≤ k  ->  16^g Hp k g i n ≤ ((k + 2)((k + 2)^2 + 4))^g
    Zg_le         16^g Zg k g ≤ ((k + 2)((k + 2)^2 + 4))^g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelLap

namespace LibSU2LevelUpper
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelSym LibSU2LevelChain
  LibSU2LevelHandle LibSU2LevelLow LibSU2LevelEven LibSU2LevelGreen LibSU2LevelFree LibSU2PathTot

/-- Last row of the handle matrix at level i. -/
def Tr (i : Nat) : Nat := sN (fun n => Hd i i n) (i + 1)

/-- **Left of the diagonal the level enters through one factor.** -/
theorem Hd_left (i d n : Nat) (h : n ≤ i) : Hd (i + d) i n = (d + 1) * Hd i i n := by
  match parity (i + n) with
  | Or.inr ⟨p, e⟩ =>
    rw [Hd_odd (i + d) i n p (Nat.le_add_right i d) (Nat.le_trans h (Nat.le_add_right i d)) e,
      Hd_odd i i n p (Nat.le_refl i) h e]; rfl
  | Or.inl ⟨p, e⟩ =>
    have a : Hd i i n = (n + 1) * (0 + 1) := Hd_val' i n 0 p h e
    rw [Hd_val' i n d p h e, a]; lib_nat

theorem Tr_step (i : Nat) : Tr (i + 2) = Tr i + (i + 3) := by
  show sN (fun n => Hd (i + 2) (i + 2) n) (i + 1) + Hd (i + 2) (i + 2) (i + 1) + Hd (i + 2) (i + 2) (i + 2) = _
  have a : Hd (i + 2) (i + 2) (i + 2) = (i + 2 + 1) * (0 + 1) := Hd_val (i + 2) (i + 2) 0 (i + 2) (Nat.le_refl _) rfl
  rw [Hd_odd (i + 2) (i + 2) (i + 1) (i + 1) (Nat.le_refl _) (Nat.le_succ _) (by lib_nat), a]
  have b : sN (fun n => Hd (i + 2) (i + 2) n) (i + 1) = Tr i := sN_congr_lt _ _ _ (fun n hn => by
    have hn' : n ≤ i := Nat.le_of_lt_succ hn
    match parity (i + n) with
    | Or.inr ⟨p, e⟩ =>
      rw [Hd_odd i i n p (Nat.le_refl i) hn' e, Hd_odd (i + 2) (i + 2) n (p + 1) (Nat.le_refl _) (Nat.le_trans hn' (Nat.le_add_right i 2))
        (by rw [show i + 2 + n = i + n + 2 by lib_nat, e]; lib_nat)]
    | Or.inl ⟨p, e⟩ =>
      have x : Hd i i n = (n + 1) * (0 + 1) := Hd_val' i n 0 p hn' e
      have y : Hd (i + 2) (i + 2) n = (n + 1) * (0 + 1) := Hd_val' (i + 2) n 0 (p + 1) (Nat.le_trans hn' (Nat.le_add_right i 2))
        (by rw [show i + 2 + n = i + n + 2 by lib_nat, e]; lib_nat)
      rw [x, y])
  rw [b]; generalize Tr i = t; lib_nat

/-- **4 Tr i ≤ (i + 2)^2.** -/
theorem Tr_le : ∀ i, 4 * Tr i ≤ (i + 2) * (i + 2)
  | 0 => by decide
  | 1 => by decide
  | i + 2 => by
    rw [Tr_step i, show 4 * (Tr i + (i + 3)) = 4 * Tr i + 4 * (i + 3) by generalize Tr i = t; lib_nat,
      show (i + 2 + 2) * (i + 2 + 2) = (i + 2) * (i + 2) + 4 * (i + 3) by lib_nat]
    exact Nat.add_le_add_right (Tr_le i) _

/-- **Row sums of the handle matrix.** -/
theorem row_val (i d : Nat) : sN (fun n => Hd (i + d) i n) (i + d + 1) + (i + 1) * (d + 1) = (d + 1) * Tr i + (i + 1) * Tr d := by
  have diag : Hd d d d = d + 1 := by
    have a : Hd d d d = (d + 1) * (0 + 1) := Hd_val d d 0 d (Nat.le_refl d) rfl
    rw [a]; exact Nat.mul_one _
  have l : sN (fun n => Hd (i + d) i n) (i + 1) = (d + 1) * Tr i := by
    unfold Tr; rw [← sN_mul_l]
    exact sN_congr_lt _ _ _ (fun n hn => Hd_left i d n (Nat.le_of_lt_succ hn))
  have r : sN (fun j => Hd (i + d) i (i + 1 + j)) d = (i + 1) * sN (fun n => Hd d d n) d := by
    rw [← sN_mul_l]
    have e := sN_rel (fun n => (i + 1) * Hd d d n) d (fun _ => 0) (fun j => Hd (i + d) i (i + 1 + j)) (fun j n h => by
      have c : Hd (i + d) i (i + 1 + j) = Hd (i + d) d n := by
        have u := Hp_cur (i + d) 1 i d (i + 1 + j) n rfl (by rw [← h]; lib_nat)
        rw [Hp_one (i + d) i (i + 1 + j) (by rw [← h]; exact Nat.le.intro (k := n) (by lib_nat)),
          Hp_one (i + d) d n (by rw [← h]; exact Nat.le.intro (k := i + j + 1) (by lib_nat))] at u
        exact u
      rw [c, Nat.zero_add, Nat.add_comm i d]
      exact (Hd_left d i n (by rw [← h]; exact Nat.le.intro (k := j + 1) (by lib_nat))).symm)
    rw [← e, sN_zero (fun _ => 0) d (fun _ _ => rfl), Nat.zero_add]
  have t : Tr d = sN (fun n => Hd d d n) d + (d + 1) := by
    show sN (fun n => Hd d d n) d + Hd d d d = _
    rw [diag]
  rw [show i + d + 1 = i + 1 + d by lib_nat, sN_split, show sN (fun n => Hd (i + d) i n) (i + 1) = _ from l, r, t]
  generalize sN (fun n => Hd d d n) d = x; generalize Tr i = y; lib_nat

/-- **4ab ≤ (a + b)^2.** -/
theorem amgm (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  match Nat.le_total a b with
  | Or.inl h => match Nat.le.dest h with
    | ⟨x, e⟩ => rw [← e]; exact Nat.le.intro (k := x * x) (by lib_nat)
  | Or.inr h => match Nat.le.dest h with
    | ⟨x, e⟩ => rw [← e]; exact Nat.le.intro (k := x * x) (by lib_nat)

theorem le_cancel (a b c : Nat) (h : a + c ≤ b + c) : a ≤ b := by
  match Nat.le.dest h with
  | ⟨x, e⟩ =>
    refine Nat.le.intro (k := x) (LibSU2LevelRefl.add_cancel_l c _ _ ?_)
    rw [Nat.add_comm c b, ← e]; lib_nat

/-- **Bound for every row sum.** -/
theorem row_le' (i d : Nat) : 16 * sN (fun n => Hd (i + d) i n) (i + d + 1) ≤ (i + d + 2) * ((i + d + 2) * (i + d + 2) + 4) := by
  have v := row_val i d
  generalize sN (fun n => Hd (i + d) i n) (i + d + 1) = R at v ⊢
  have p1 := Nat.mul_le_mul_left (d + 1) (Tr_le i)
  have p2 := Nat.mul_le_mul_left (i + 1) (Tr_le d)
  have s := Nat.add_le_add p1 p2
  have q : 4 * R ≤ (i + d + 2) * ((i + 1) * (d + 1) + 1) := by
    refine le_cancel _ _ (4 * ((i + 1) * (d + 1))) ?_
    have e1 : 4 * R + 4 * ((i + 1) * (d + 1)) = (d + 1) * (4 * Tr i) + (i + 1) * (4 * Tr d) := by
      rw [show 4 * R + 4 * ((i + 1) * (d + 1)) = 4 * (R + (i + 1) * (d + 1)) by lib_nat, v]
      generalize Tr i = x; generalize Tr d = y; lib_nat
    have e2 : (i + d + 2) * ((i + 1) * (d + 1) + 1) + 4 * ((i + 1) * (d + 1)) = (d + 1) * ((i + 2) * (i + 2)) + (i + 1) * ((d + 2) * (d + 2)) := by lib_nat
    rw [e1, e2]; exact s
  have a := amgm (i + 1) (d + 1)
  rw [show i + 1 + (d + 1) = i + d + 2 by lib_nat] at a
  have q4 := Nat.mul_le_mul_left 4 q
  rw [show 4 * (4 * R) = 16 * R by lib_nat,
    show 4 * ((i + d + 2) * ((i + 1) * (d + 1) + 1)) = (i + d + 2) * (4 * ((i + 1) * (d + 1)) + 4) by lib_nat] at q4
  exact Nat.le_trans q4 (Nat.mul_le_mul_left _ (Nat.add_le_add_right a 4))

theorem row_le (k i : Nat) (hi : i ≤ k) : 16 * sN (fun n => Hd k i n) (k + 1) ≤ (k + 2) * ((k + 2) * (k + 2) + 4) := by
  match Nat.le.dest hi with
  | ⟨d, e⟩ => rw [← e]; exact row_le' i d

theorem sN_le_lt (f g : Nat → Nat) : ∀ M, (∀ n, n < M → f n ≤ g n) → sN f M ≤ sN g M
  | 0, _ => Nat.le_refl 0
  | M + 1, h => Nat.add_le_add (sN_le_lt f g M (fun n hn => h n (Nat.lt_succ_of_lt hn))) (h M (Nat.lt_succ_self M))

theorem dl_le (a b : Nat) : dl a b ≤ 1 := by
  match dl_01 a b with
  | Or.inl h => rw [h]; exact Nat.zero_le 1
  | Or.inr h => rw [h]; exact Nat.le_refl 1

/-- **Bound for every entry of every power.** -/
theorem Hp_le (k n : Nat) : ∀ g i, i ≤ k → 16 ^ g * Hp k g i n ≤ ((k + 2) * ((k + 2) * (k + 2) + 4)) ^ g
  | 0, i, _ => by show 1 * dl i n ≤ 1; rw [Nat.one_mul]; exact dl_le i n
  | g + 1, i, hi => by
    show 16 ^ g * 16 * sN (fun m => Hd k i m * Hp k g m n) (k + 1) ≤ ((k + 2) * ((k + 2) * (k + 2) + 4)) ^ g * ((k + 2) * ((k + 2) * (k + 2) + 4))
    have b := Nat.mul_le_mul_left (((k + 2) * ((k + 2) * (k + 2) + 4)) ^ g) (row_le k i hi)
    refine Nat.le_trans ?_ b
    have t : sN (fun m => 16 * (Hd k i m * (16 ^ g * Hp k g m n))) (k + 1)
        ≤ sN (fun m => 16 * (Hd k i m * ((k + 2) * ((k + 2) * (k + 2) + 4)) ^ g)) (k + 1) :=
      sN_le_lt _ _ _ (fun m hm => Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Hp_le k n g m (Nat.le_of_lt_succ hm))))
    generalize ((k + 2) * ((k + 2) * (k + 2) + 4)) ^ g = B at t ⊢
    generalize 16 ^ g = D at t ⊢
    have e1 : D * 16 * sN (fun m => Hd k i m * Hp k g m n) (k + 1) = sN (fun m => 16 * (Hd k i m * (D * Hp k g m n))) (k + 1) := by
      rw [← sN_mul_l]; exact sN_congr _ _ (fun m => by generalize Hd k i m = x; generalize Hp k g m n = y; lib_nat) _
    have e2 : B * (16 * sN (fun n => Hd k i n) (k + 1)) = sN (fun m => 16 * (Hd k i m * B)) (k + 1) := by
      rw [← sN_mul_l, ← sN_mul_l]; exact sN_congr _ _ (fun m => by generalize Hd k i m = x; lib_nat) _
    rw [e1, e2]; exact t

/-- **Upper bound in every genus.** -/
theorem Zg_le (k g : Nat) : 16 ^ g * Zg k g ≤ ((k + 2) * ((k + 2) * (k + 2) + 4)) ^ g := Hp_le k 0 g 0 (Nat.zero_le k)

end LibSU2LevelUpper

#print axioms LibSU2LevelUpper.Hd_left
#print axioms LibSU2LevelUpper.Tr_step
#print axioms LibSU2LevelUpper.Tr_le
#print axioms LibSU2LevelUpper.row_val
#print axioms LibSU2LevelUpper.amgm
#print axioms LibSU2LevelUpper.le_cancel
#print axioms LibSU2LevelUpper.row_le'
#print axioms LibSU2LevelUpper.row_le
#print axioms LibSU2LevelUpper.sN_le_lt
#print axioms LibSU2LevelUpper.dl_le
#print axioms LibSU2LevelUpper.Hp_le
#print axioms LibSU2LevelUpper.Zg_le
