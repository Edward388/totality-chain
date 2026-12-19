/-
  lib/SU2LevelFour.lean — T46 shared library: the genus 4 count of SU(2) at level k in closed form
  (lib/SU2LevelLap, lib/SU2LevelThree).
    one_step      i + 1 ≤ K  ->  Σ_l fus (K+1) (i+1) 1 l f l = f i + f (i + 2)
    two_step'     i + 3 ≤ K  ->  Σ_m Ch (K+1) [1, 1] (i+2) m f m = f i + 2 f (i + 2) + f (i + 4)
    col_val       m = 2p, k = m + d  ->  12 Hp k 2 m 0 = (m+d+2)(d+1)((m+1)(m+2d+3) + 3)
    Su            sums over u = k + 1, k − 1, k − 3, ... > 0;  Su2, Su4, Su6 their closed forms for u^2, u^4, u^6
    genus_four    30240 Zg k 4 = 4 (k+1)(k+2)^3(k+3)(2(k+2)^4 + 23(k+2)^2 + 191)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelLap
import lib.SU2LevelThree
import lib.NatBig

namespace LibSU2LevelFour
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelRow LibSU2LevelChain
  LibSU2LevelHandle LibSU2LevelLow LibSU2LevelGreen LibSU2LevelLap LibSU2LevelThree LibSU2LevelRefl LibSU2LevelSym

/-- **One step of fusion with chi_1 away from the walls.** -/
theorem one_step (K i : Nat) (hi : i + 1 ≤ K) (f : Nat → Nat) :
    sN (fun l => fus (K + 1) (i + 1) 1 l * f l) (K + 1 + 1) = f i + f (i + 2) := by
  have hik : i ≤ K := Nat.le_of_succ_le hi
  have pt : ∀ l, l < K + 1 + 1 → fus (K + 1) (i + 1) 1 l * f l = f l * dl l i + f l * dl l (i + 2) := by
    intro l hl
    have z : fus K i 0 l = dl i l := by
      match Nat.lt_or_ge K l with
      | Or.inr h => exact fus_unit K i l hik h
      | Or.inl h => rw [Nat.le_antisymm (Nat.le_of_lt_succ hl) h, fus_wall_n, dl_lt i (K + 1) (Nat.lt_succ_of_le hik)]
    have e : fus (K + 1) (i + 1) 1 l = dl i l + dl (i + 2) l := by
      rw [← z]; exact LibSU2LevelGenus.fus_ss K i 0 l (Nat.le_of_lt_succ hl)
    rw [e, LibSU2PathSym.dl_symm i l, LibSU2PathSym.dl_symm (i + 2) l]
    generalize dl l i = x; generalize dl l (i + 2) = y; generalize f l = z; lib_natb
  rw [sN_congr_lt _ _ _ pt, sN_add, (sum_delta f i (K + 1)).1 (Nat.le_succ_of_le hik), (sum_delta f (i + 2) (K + 1)).1 (Nat.succ_le_succ hi)]

/-- **Two steps away from the walls.** -/
theorem two_step' (K i : Nat) (hi : i + 3 ≤ K) (f : Nat → Nat) :
    sN (fun m => Ch (K + 1) [1, 1] (i + 2) m * f m) (K + 1 + 1) = f i + 2 * f (i + 2) + f (i + 4) := by
  have a : sN (fun m => Ch (K + 1) [1, 1] (i + 2) m * f m) (K + 1 + 1)
      = sN (fun l => fus (K + 1) (i + 2) 1 l * sN (fun m => fus (K + 1) l 1 m * f m) (K + 1 + 1)) (K + 1 + 1) := by
    rw [sN_assoc (fus (K + 1) (i + 2) 1) (fun l m => fus (K + 1) l 1 m) f (K + 1 + 1)]
    refine sN_congr_lt _ _ _ (fun m hm => congrArg (· * f m) ?_)
    show sN (fun l => fus (K + 1) (i + 2) 1 l * Ch (K + 1) [1] l m) (K + 1 + 1) = _
    exact sN_congr _ _ (fun l => by rw [Ch_one (K + 1) l 1 m (Nat.le_of_lt_succ hm)]) _
  rw [a, one_step K (i + 1) (Nat.le_of_succ_le hi) (fun l => sN (fun m => fus (K + 1) l 1 m * f m) (K + 1 + 1))]
  show sN (fun m => fus (K + 1) (i + 1) 1 m * f m) (K + 1 + 1) + sN (fun m => fus (K + 1) (i + 2 + 1) 1 m * f m) (K + 1 + 1) = _
  rw [one_step K i (Nat.le_trans (Nat.le_add_right (i + 1) 2) hi) f, one_step K (i + 2) hi f]
  show f i + f (i + 2) + (f (i + 2) + f (i + 4)) = _
  generalize f i = x; generalize f (i + 2) = y; generalize f (i + 4) = z; lib_natb

theorem C2 : ∀ n, 2 * LibBinom.C (n + 2) 2 = (n + 1) * (n + 2)
  | 0 => rfl
  | n + 1 => by
    show 2 * (LibBinom.C (n + 2) 1 + LibBinom.C (n + 2) 2) = _
    rw [Nat.mul_add, C2 n, LibBinomRem.C_one]; lib_natb

theorem C3 : ∀ n, 6 * LibBinom.C (n + 3) 3 = (n + 1) * (n + 2) * (n + 3)
  | 0 => rfl
  | n + 1 => by
    show 6 * (LibBinom.C (n + 3) 2 + LibBinom.C (n + 3) 3) = _
    have a : 2 * LibBinom.C (n + 3) 2 = (n + 2) * (n + 3) := C2 (n + 1)
    rw [show 6 * (LibBinom.C (n + 3) 2 + LibBinom.C (n + 3) 3) = 3 * (2 * LibBinom.C (n + 3) 2) + 6 * LibBinom.C (n + 3) 3 by
      generalize LibBinom.C (n + 3) 2 = x; generalize LibBinom.C (n + 3) 3 = y; lib_natb, a, C3 n]; lib_natb

/-- The value of 12 (H^2)_(m 0). -/
def cv4 (m d : Nat) : Nat := (m + d + 2) * (d + 1) * ((m + 1) * (m + 2 * d + 3) + 3)

theorem one_col (K p d : Nat) (h : p + p + d = K + 1) : Hp (K + 1) 1 (p + p) 0 = d + 1 := by
  have hp : p + p ≤ K + 1 := by rw [← h]; exact Nat.le_add_right _ _
  rw [Hp_one (K + 1) (p + p) 0 (Nat.zero_le _), Hd_symm (K + 1) (p + p) 0 hp (Nat.zero_le _), Hd_vac (K + 1) (p + p) hp, ← h]
  exact tr_even p d

theorem col_zero (K d : Nat) (h : 0 + d = K + 1) : 12 * Hp (K + 1) 2 0 0 = cv4 0 d := by
  have e : d = K + 1 := (Nat.zero_add d).symm.trans h
  have g : Hp (K + 1) 2 0 0 = LibBinom.C (K + 1 + 3) 3 := genus_two (K + 1)
  rw [g, show 12 * LibBinom.C (K + 1 + 3) 3 = 2 * (6 * LibBinom.C (K + 1 + 3) 3) by
    generalize LibBinom.C (K + 1 + 3) 3 = y; lib_natb, C3 (K + 1), e]
  unfold cv4; lib_natb

theorem col_two (K d : Nat) (h : 2 + d = K + 1) : 12 * Hp (K + 1) 2 2 0 = cv4 2 d := by
  have r := lap_pow K 1 0 0 (Nat.zero_le _)
  have h2 : 2 ≤ K + 1 := by rw [← h]; exact Nat.le_add_right _ _
  rw [two_sum_row K (fun a => Hp (K + 1) (1 + 1) a 0), (sum_delta (fun a => Hp (K + 1) (1 + 1) a 0) 2 (K + 1)).1 h2,
    show Hp (K + 1) 1 0 0 = K + 1 + 1 from one_col K 0 (K + 1) (Nat.zero_add _)] at r
  have z := col_zero K (d + 2) (by rw [← h]; lib_natb)
  have hk : K + 1 = d + 2 := by rw [← h]; lib_natb
  rw [hk] at r z ⊢
  generalize Hp (d + 2) 2 0 0 = a at r z; generalize Hp (d + 2) 2 2 0 = b at r ⊢
  have r' : a + b + 2 * (d + 2 + 2) * (d + 2 + 1) = 4 * a := r
  refine add_cancel_l (12 * a + 24 * ((d + 4) * (d + 3))) _ _ ?_
  rw [show 12 * a + 24 * ((d + 4) * (d + 3)) + 12 * b = 12 * (a + b + 2 * (d + 2 + 2) * (d + 2 + 1)) by lib_natb, r',
    show 12 * (4 * a) = 4 * (12 * a) by lib_natb, z]
  unfold cv4; lib_natb

/-- **First column of the square of the handle matrix.** -/
theorem col_val (K : Nat) : ∀ p d, p + p + d = K + 1 → 12 * Hp (K + 1) 2 (p + p) 0 = cv4 (p + p) d
  | 0, d, h => col_zero K d h
  | 1, d, h => col_two K d h
  | p + 2, d, h => by
    have eqK : K + 1 = p + p + d + 4 := by rw [← h]; lib_natb
    have hK : p + p + 3 ≤ K := by
      rw [show K = p + p + d + 3 from Nat.succ.inj eqK]; exact Nat.le.intro (k := d) (by lib_natb)
    have a := col_val K p (d + 4) (by rw [eqK]; lib_natb)
    have b := col_val K (p + 1) (d + 2) (by rw [eqK]; lib_natb)
    have r := lap_pow K 1 (p + p + 2) 0 (Nat.le_trans (Nat.le_succ _) (Nat.le_succ_of_le hK))
    have o : Hp (K + 1) 1 (p + p + 2) 0 = d + 3 := by
      rw [show p + p + 2 = p + 1 + (p + 1) by lib_natb]; exact one_col K (p + 1) (d + 2) (by rw [eqK]; lib_natb)
    rw [two_step' K (p + p) hK (fun m => Hp (K + 1) (1 + 1) m 0), o] at r
    have r' : Hp (K + 1) 2 (p + p) 0 + 2 * Hp (K + 1) 2 (p + p + 2) 0 + Hp (K + 1) 2 (p + p + 4) 0 + 2 * (K + 1 + 2) * (d + 3)
        = 4 * Hp (K + 1) 2 (p + p + 2) 0 := r
    rw [show p + 1 + (p + 1) = p + p + 2 by lib_natb] at b
    rw [show p + 2 + (p + 2) = p + p + 4 by lib_natb]
    rw [eqK] at r' a b ⊢
    generalize Hp (p + p + d + 4) 2 (p + p) 0 = x at r' a; generalize Hp (p + p + d + 4) 2 (p + p + 2) 0 = y at r' b
    generalize Hp (p + p + d + 4) 2 (p + p + 4) 0 = w at r' ⊢
    refine add_cancel_l (12 * x + 2 * (12 * y) + 24 * ((p + p + d + 6) * (d + 3))) _ _ ?_
    rw [show 12 * x + 2 * (12 * y) + 24 * ((p + p + d + 6) * (d + 3)) + 12 * w
        = 12 * (x + 2 * y + w + 2 * (p + p + d + 4 + 2) * (d + 3)) by lib_natb, r', show 12 * (4 * y) = 4 * (12 * y) by lib_natb, a, b]
    unfold cv4; generalize p + p = m; lib_natb

/-- Σ phi u over u = k + 1, k − 1, ..., u > 0. -/
def Su (phi : Nat → Nat) : Nat → Nat
  | 0 => phi 1
  | 1 => phi 2
  | k + 2 => Su phi k + phi (k + 3)

theorem Su_sum (phi : Nat → Nat) : ∀ k (w : Nat → Nat), (∀ p d, p + p + d = k → w (p + p) = phi (d + 1)) →
    (∀ p, p + p + 1 ≤ k → w (p + p + 1) = 0) → sN w (k + 1) = Su phi k
  | 0, w, h, _ => by show 0 + w 0 = phi 1; rw [Nat.zero_add]; exact h 0 0 rfl
  | 1, w, h, o => by
    show 0 + w 0 + w 1 = phi 2
    rw [show w 1 = 0 from o 0 (Nat.le_refl 1), show w 0 = phi 2 from h 0 1 rfl]; exact Nat.zero_add _
  | k + 2, w, h, o => by
    show sN w (k + 1 + 1 + 1) = Su phi k + phi (k + 3)
    rw [front2 w (k + 1), Su_sum phi k (fun m => w (m + 1 + 1))
        (fun p d e => by
          show w (p + p + 2) = _
          rw [show p + p + 2 = p + 1 + (p + 1) by lib_natb]; exact h (p + 1) d (by rw [← e]; lib_natb))
        (fun p e => by
          show w (p + p + 1 + 2) = 0
          rw [show p + p + 1 + 2 = p + 1 + (p + 1) + 1 by lib_natb]
          exact o (p + 1) (by rw [show p + 1 + (p + 1) + 1 = p + p + 1 + 2 by lib_natb]; exact Nat.add_le_add_right e 2)),
      show w 1 = 0 from o 0 (Nat.succ_le_succ (Nat.zero_le _)), show w 0 = phi (k + 3) from h 0 (k + 2) (Nat.zero_add _)]
    show phi (k + 3) + 0 + Su phi k = _
    exact Nat.add_comm _ _

theorem Su2 : ∀ k, 6 * Su (fun u => u * u) k = (k + 1) * (k + 2) * (k + 3)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show 6 * (Su (fun u => u * u) k + (k + 3) * (k + 3)) = _
    rw [Nat.mul_add, Su2 k]; lib_natb

theorem Su4 : ∀ k, 30 * Su (fun u => u * u * (u * u)) k = (k + 1) * (k + 2) * (k + 3) * (3 * (k * k) + 12 * k + 5)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show 30 * (Su (fun u => u * u * (u * u)) k + (k + 3) * (k + 3) * ((k + 3) * (k + 3))) = _
    rw [Nat.mul_add, Su4 k]; lib_natb

/-- Quartic factor of the sum of sixth powers. -/
def q6 (k : Nat) : Nat := 3 * (k * k * (k * k)) + 24 * (k * k * k) + 54 * (k * k) + 24 * k + 7

theorem q6_step (k : Nat) : (k + 1) * (k + 2) * q6 k + 42 * ((k + 3) * (k + 3) * ((k + 3) * ((k + 3) * (k + 3)))) = (k + 4) * (k + 5) * q6 (k + 2) := by
  unfold q6; lib_natb

theorem Su6 : ∀ k, 42 * Su (fun u => u * u * (u * u) * (u * u)) k = (k + 1) * (k + 2) * (k + 3) * q6 k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show 42 * (Su (fun u => u * u * (u * u) * (u * u)) k + (k + 3) * (k + 3) * ((k + 3) * (k + 3)) * ((k + 3) * (k + 3))) = (k + 3) * (k + 4) * (k + 5) * q6 (k + 2)
    rw [Nat.mul_add, Su6 k, show (k + 3) * (k + 4) * (k + 5) * q6 (k + 2) = (k + 3) * ((k + 4) * (k + 5) * q6 (k + 2)) by
      generalize q6 (k + 2) = y; lib_natb, ← q6_step k]
    generalize k + 1 = a; generalize k + 2 = b; generalize k + 3 = c; generalize q6 k = y; lib_natb

theorem Su_add (f g : Nat → Nat) : ∀ k, Su (fun u => f u + g u) k = Su f k + Su g k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show Su (fun u => f u + g u) k + (f (k + 3) + g (k + 3)) = Su f k + f (k + 3) + (Su g k + g (k + 3))
    rw [Su_add f g k]; generalize Su f k = a; generalize Su g k = b; lib_natb

theorem Su_mul (c : Nat) (f : Nat → Nat) : ∀ k, Su (fun u => c * f u) k = c * Su f k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show Su (fun u => c * f u) k + c * f (k + 3) = c * (Su f k + f (k + 3))
    rw [Su_mul c f k, Nat.mul_add]

/-- **Z_4 is the sum of the squares of the first column of H^2.** -/
theorem four_sq (k : Nat) : Zg k 4 = sN (fun m => Hp k 2 m 0 * Hp k 2 m 0) (k + 1) := by
  refine (Hp_add k 2 0 2 0 (Nat.zero_le k)).trans (sN_congr_lt _ _ _ (fun m hm => ?_))
  have hm' : m ≤ k := Nat.le_of_lt_succ hm
  have e : Hp k 2 0 m = Hp k 2 m 0 := by
    rw [Hp_mu k 2 0 m (Nat.zero_le k) hm', Hp_mu k 2 m 0 hm' (Nat.zero_le k)]
    exact sN_congr _ _ (fun a => by rw [fus_rev k 0 a m]) _
  show Hp k 2 0 m * Hp k 2 m 0 = _
  rw [e]

/-- The relation between the terms of Z_4 and the even power sums, c = (k + 2)^2 + 3. -/
theorem term_rel (m d : Nat) : cv4 m d * cv4 m d
      + 2 * ((m + d + 2) * (m + d + 2) + 3) * ((m + d + 2) * (m + d + 2)) * ((d + 1) * (d + 1) * ((d + 1) * (d + 1)))
    = (m + d + 2) * (m + d + 2) * (((m + d + 2) * (m + d + 2) + 3) * ((m + d + 2) * (m + d + 2) + 3) * ((d + 1) * (d + 1))
      + (d + 1) * (d + 1) * ((d + 1) * (d + 1)) * ((d + 1) * (d + 1))) := by
  have g : (m + d + 2) * (m + d + 2) + 3 = (m + 1) * (m + 2 * d + 3) + 3 + (d + 1) * (d + 1) := by lib_natb
  rw [g]; unfold cv4
  generalize (m + 1) * (m + 2 * d + 3) + 3 = y; generalize m + d + 2 = x; generalize d + 1 = u; lib_natb

/-- Weight 0 at odd m and ph (k + 1 − m) at even m, for m ≤ k. -/
def wt (ph : Nat → Nat) (k m : Nat) : Nat := sN (fun d => dl (m + d) k * ph (d + 1) * dl (tr_ (m + d) m) (d + 1)) (k + 1)

theorem wt_even (ph : Nat → Nat) (k p d : Nat) (h : p + p + d = k) : wt ph k (p + p) = ph (d + 1) := by
  unfold wt
  have hd : d ≤ k := le_of_sum' h
  rw [sN_congr_lt _ (fun e => ph (e + 1) * dl e d) (k + 1) (fun e _ => by
    rw [tr_even p e, dl_self (e + 1), Nat.mul_one, Nat.mul_comm]
    refine congrArg (ph (e + 1) * ·) ?_
    match Nat.decEq e d with
    | isTrue x => rw [x, h, dl_self, dl_self]
    | isFalse x => rw [dl_ne e d x, dl_ne (p + p + e) k (fun y => x (add_cancel_l (p + p) e d (y.trans h.symm)))])]
  exact (sum_delta (fun e => ph (e + 1)) d k).1 hd

theorem wt_odd (ph : Nat → Nat) (k p : Nat) : wt ph k (p + p + 1) = 0 := by
  refine sN_zero _ _ (fun d _ => ?_)
  show dl (p + p + 1 + d) k * ph (d + 1) * dl (tr_ (p + p + 1 + d) (p + p + 1)) (d + 1) = 0
  rw [tr_odd, dl_lt 0 (d + 1) (Nat.zero_lt_succ d), Nat.mul_zero]

theorem wt_sum (ph : Nat → Nat) (k : Nat) : sN (wt ph k) (k + 1) = Su ph k :=
  Su_sum ph k (wt ph k) (fun p d h => wt_even ph k p d h) (fun p _ => wt_odd ph k p)

/-- **The relation summed over the column.** -/
theorem sum_rel (K x c : Nat) (hx : x = K + 1 + 2) (hc : c = x * x + 3) :
    144 * Zg (K + 1) 4 + 2 * c * (x * x) * Su (fun u => u * u * (u * u)) (K + 1)
      = x * x * (c * c * Su (fun u => u * u) (K + 1) + Su (fun u => u * u * (u * u) * (u * u)) (K + 1)) := by
  have l : 144 * Zg (K + 1) 4 + 2 * c * (x * x) * Su (fun u => u * u * (u * u)) (K + 1)
      = Su (fun u => x * x * (c * c * (u * u) + u * u * (u * u) * (u * u))) (K + 1) := by
    rw [← wt_sum (fun u => u * u * (u * u)) (K + 1), four_sq, ← sN_mul_l, ← sN_mul_l, ← sN_add]
    refine Su_sum _ (K + 1) _ (fun p d h => ?_) (fun p h => ?_)
    · show 144 * (Hp (K + 1) 2 (p + p) 0 * Hp (K + 1) 2 (p + p) 0) + 2 * c * (x * x) * wt (fun u => u * u * (u * u)) (K + 1) (p + p) = _
      have ex : x = p + p + d + 2 := by rw [hx, ← h]
      rw [wt_even _ (K + 1) p d h, show ∀ y : Nat, 144 * (y * y) = 12 * y * (12 * y) from fun y => by lib_natb, col_val K p d h, hc, ex]
      exact term_rel (p + p) d
    · show 144 * (Hp (K + 1) 2 (p + p + 1) 0 * Hp (K + 1) 2 (p + p + 1) 0) + 2 * c * (x * x) * wt (fun u => u * u * (u * u)) (K + 1) (p + p + 1) = 0
      rw [wt_odd, Hp_odd (K + 1) 0 (Nat.zero_le _) 2 (p + p + 1) p h rfl, Nat.mul_zero]; rfl
  rw [l, Su_mul (x * x) (fun u => c * c * (u * u) + u * u * (u * u) * (u * u)), Su_add (fun u => c * c * (u * u)) (fun u => u * u * (u * u) * (u * u)),
    Su_mul (c * c) (fun u => u * u)]

/-- The quartic identity behind the closed form, z = (k + 2)^2. -/
theorem quart (k : Nat) : 35 * (((k + 2) * (k + 2) + 3) * ((k + 2) * (k + 2) + 3)) + 5 * q6 k
    = 14 * ((k + 2) * (k + 2) + 3) * (3 * (k * k) + 12 * k + 5)
      + 4 * (2 * ((k + 2) * (k + 2) * ((k + 2) * (k + 2))) + 23 * ((k + 2) * (k + 2)) + 191) := by
  unfold q6; lib_natb

/-- Elimination of the power sums. -/
theorem elim4 (Z x c s2 s4 s6 P a4 a6 F : Nat) (h : 144 * Z + 2 * c * (x * x) * s4 = x * x * (c * c * s2 + s6))
    (h2 : 6 * s2 = P) (h4 : 30 * s4 = P * a4) (h6 : 42 * s6 = P * a6) (q : 35 * (c * c) + 5 * a6 = 14 * c * a4 + 4 * F) :
    30240 * Z = 4 * (x * x * P * F) := by
  refine add_cancel_l (14 * c * (x * x) * (30 * s4)) _ _ ?_
  rw [show 14 * c * (x * x) * (30 * s4) + 30240 * Z = 210 * (144 * Z + 2 * c * (x * x) * s4) by lib_natb, h,
    show 210 * (x * x * (c * c * s2 + s6)) = x * x * (35 * (c * c) * (6 * s2) + 5 * (42 * s6)) by lib_natb, h2, h4, h6,
    show x * x * (35 * (c * c) * P + 5 * (P * a6)) = x * x * P * (35 * (c * c) + 5 * a6) by lib_natb, q]
  lib_natb

/-- **Genus 4: 7560 Z_4 = (k+1)(k+2)^3(k+3)(2(k+2)^4 + 23(k+2)^2 + 191), multiplied by 4.** -/
theorem genus_four : ∀ k, 30240 * Zg k 4 = 4 * ((k + 2) * (k + 2) * ((k + 1) * (k + 2) * (k + 3))
    * (2 * ((k + 2) * (k + 2) * ((k + 2) * (k + 2))) + 23 * ((k + 2) * (k + 2)) + 191))
  | 0 => by decide
  | K + 1 => elim4 _ (K + 1 + 2) _ _ _ _ _ _ _ _ (sum_rel K (K + 1 + 2) _ rfl rfl) (Su2 (K + 1)) (Su4 (K + 1)) (Su6 (K + 1)) (quart (K + 1))

end LibSU2LevelFour

#print axioms LibSU2LevelFour.one_step
#print axioms LibSU2LevelFour.two_step'
#print axioms LibSU2LevelFour.C2
#print axioms LibSU2LevelFour.C3
#print axioms LibSU2LevelFour.one_col
#print axioms LibSU2LevelFour.col_zero
#print axioms LibSU2LevelFour.col_two
#print axioms LibSU2LevelFour.col_val
#print axioms LibSU2LevelFour.Su_sum
#print axioms LibSU2LevelFour.Su2
#print axioms LibSU2LevelFour.Su4
#print axioms LibSU2LevelFour.q6_step
#print axioms LibSU2LevelFour.Su6
#print axioms LibSU2LevelFour.Su_add
#print axioms LibSU2LevelFour.Su_mul
#print axioms LibSU2LevelFour.four_sq
#print axioms LibSU2LevelFour.term_rel
#print axioms LibSU2LevelFour.wt_even
#print axioms LibSU2LevelFour.wt_odd
#print axioms LibSU2LevelFour.wt_sum
#print axioms LibSU2LevelFour.sum_rel
#print axioms LibSU2LevelFour.quart
#print axioms LibSU2LevelFour.elim4
#print axioms LibSU2LevelFour.genus_four
