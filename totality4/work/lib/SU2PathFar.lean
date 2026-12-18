/-
  lib/SU2PathFar.lean — T46 shared library: half-line walks Pw(b, i, c) (lib/SU2PathCK) far from the wall, parity, and
  total counts: the Clebsch–Gordan rule chi_s chi_1^b = Σ_u C(b, u) chi_(s − b + 2u) for s ≥ b.
    far_binom    Pw(b, i + b, i + 2u) = C(b, u)
    even_ne_odd  2a ≠ 2q + 1
    Pw_parity    i + c + b = 2q + 1  ->  Pw(b, i, c) = 0
    tot_path     i + b + 1 < R  ->  Σ_(c≤R) Pw(b+1, i, c) + Pw(b, i, 0) = 2 Σ_(c≤R) Pw(b, i, c)
    tot_far      b ≤ s, s + b < R  ->  Σ_(c≤R) Pw(b, s, c) = 2^b
    far_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2PathMoments

namespace LibSU2PathFar
open LibSatoTateExp (Bf)
open LibBinom LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2PathMoments LibSU2BfMoments

/-- **Far from the wall: Pw(b, i + b, i + 2u) = C(b, u).** -/
theorem far_binom : ∀ b i u, Pw b (i + b) (i + 2 * u) = C b u
  | 0, i, 0 => by show dl (i + 0) (i + 0) = 1; show (bif Nat.beq i i then 1 else 0) = 1; rw [beq_self]; rfl
  | 0, i, u + 1 => by
    show (bif Nat.beq (i + 0) (i + 2 * (u + 1)) then 1 else 0) = 0
    rw [beq_lt (i + 0) (i + 2 * (u + 1)) (by rw [show i + 2 * (u + 1) = i + 0 + (2 * u + 1) + 1 by lib_nat]; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))]
    rfl
  | b + 1, i, u => by
    rw [first_step]
    show Pw b (i + b) (i + 2 * u) + Pw b (i + b + 2) (i + 2 * u) = C (b + 1) u
    rw [far_binom b i u]
    match u with
    | 0 =>
      rw [Pw_symm, Pw_far b (i + 2 * 0) (i + b + 2) (by rw [show i + 2 * 0 + b = i + b by lib_nat]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)),
        C_zero_right, C_zero_right]
    | u + 1 =>
      rw [show i + b + 2 = (i + 2) + b by lib_nat, show i + 2 * (u + 1) = (i + 2) + 2 * u by lib_nat, far_binom b (i + 2) u,
        pascal]
      exact Nat.add_comm _ _

theorem even_ne_odd : ∀ a q, 2 * a ≠ 2 * q + 1
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => Nat.noConfusion (Nat.succ.inj (((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans h).trans
      (by lib_nat : 2 * 0 + 1 = 0 + 1)))
  | a + 1, q + 1, h => even_ne_odd a q (Nat.succ.inj (Nat.succ.inj (((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans h).trans
      (by lib_nat : 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1))))

/-- **Parity: Pw(b, i, c) = 0 when i + c + b is odd.** -/
theorem Pw_parity : ∀ b i c q, i + c + b = 2 * q + 1 → Pw b i c = 0
  | 0, i, c, q, h => by
    show (bif Nat.beq i c then 1 else 0) = 0
    match Nat.lt_or_ge i c with
    | Or.inl hl => rw [beq_lt i c hl]; rfl
    | Or.inr hg =>
      match Nat.lt_or_ge c i with
      | Or.inl hl => rw [beq_gt i c hl]; rfl
      | Or.inr hg' =>
        have e : i = c := Nat.le_antisymm hg' hg
        subst e
        exact absurd (show 2 * i = 2 * q + 1 by rw [← h]; lib_nat) (even_ne_odd i q)
  | b + 1, i, 0, q, h => by
    show Pw b i 1 = 0
    exact Pw_parity b i 1 q (by rw [← h]; lib_nat)
  | b + 1, i, c + 1, q, h => by
    show Pw b i c + Pw b i (c + 2) = 0
    match q with
    | 0 =>
      exact absurd (Nat.succ.inj (((by lib_nat : i + c + b + 1 + 1 = i + (c + 1) + (b + 1)).trans h).trans
        (by lib_nat : 2 * 0 + 1 = 0 + 1))) (fun e => Nat.noConfusion e)
    | q + 1 =>
      rw [Pw_parity b i c q (Nat.succ.inj (Nat.succ.inj (((by lib_nat : i + c + b + 1 + 1 = i + (c + 1) + (b + 1)).trans h).trans
          (by lib_nat : 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1)))),
        Pw_parity b i (c + 2) (q + 1) (by rw [← h]; lib_nat)]

/-- **Total count: Σ Pw(b+1, i, c) + Pw(b, i, 0) = 2 Σ Pw(b, i, c).** -/
theorem tot_path (b i R : Nat) (h : i + b + 1 < R) :
    sN (fun c => Pw (b + 1) i c) (R + 1) + Pw b i 0 = 2 * sN (fun c => Pw b i c) (R + 1) := by
  have t := step_sum (fun _ => 1) b i R h
  rw [sN_congr (fun c => 1 * Pw (b + 1) i c) (fun c => Pw (b + 1) i c) (fun _ => Nat.one_mul _) (R + 1)] at t
  rw [t, sN_front (fun c => gs (fun _ => 1) c * Pw b i c) R, sN_front (fun c => Pw b i c) R,
    sN_congr (fun r => gs (fun _ => 1) (r + 1) * Pw b i (r + 1)) (fun r => 2 * Pw b i (r + 1)) (fun _ => rfl) R, sN_mul_left]
  show 1 * Pw b i 0 + 2 * sN (fun r => Pw b i (r + 1)) R + Pw b i 0 = 2 * (Pw b i 0 + sN (fun r => Pw b i (r + 1)) R)
  generalize Pw b i 0 = a; generalize sN (fun r => Pw b i (r + 1)) R = s
  lib_nat

/-- **Far from the wall the total count doubles: Σ_(c≤R) Pw(b, s, c) = 2^b for b ≤ s, s + b < R.** -/
theorem tot_far (s R : Nat) : ∀ b, b ≤ s → s + b < R → sN (fun c => Pw b s c) (R + 1) = 2 ^ b
  | 0, _, h => by
    have e := base_sum (fun _ => 1) s R (Nat.le_of_lt h)
    rw [sN_congr (fun c => 1 * Pw 0 s c) (fun c => Pw 0 s c) (fun _ => Nat.one_mul _) (R + 1)] at e
    exact e
  | b + 1, hb, h => by
    have t := tot_path b s R h
    rw [Pw_symm b s 0, Pw_far b 0 s (by rw [Nat.zero_add]; exact hb), Nat.add_zero,
      tot_far s R b (Nat.le_of_succ_le hb) (Nat.lt_of_succ_lt h)] at t
    rw [t]
    show 2 * 2 ^ b = 2 ^ b * 2
    exact Nat.mul_comm _ _

/-- **Spot checks.** -/
theorem far_check : Pw 3 5 4 = 3 ∧ Pw 4 1 2 = 0 ∧ sN (fun c => Pw 3 4 c) 9 = 8 := by decide

end LibSU2PathFar

#print axioms LibSU2PathFar.far_binom
#print axioms LibSU2PathFar.even_ne_odd
#print axioms LibSU2PathFar.Pw_parity
#print axioms LibSU2PathFar.tot_path
#print axioms LibSU2PathFar.tot_far
#print axioms LibSU2PathFar.far_check
