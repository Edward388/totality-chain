/-
  lib/acc/AccJzsLin.lean — T46 shared library, P vs NP cell 5' (round 1286, linear jzs ladder: the circuit step).
  bottom_lin: any function F of the residues mod 6 of r weighted input sums (any circuit above a bottom layer of
  r MOD_6 gates) cannot compute the second count bit on n inputs once 2 * 6^r * 15^n < 16^n.
  bottom_lin28: the same for n >= 28 r + 11 (linear in r, against (r+2)(2r+3) in AccJzsAny.bottom_sqrt).
  Proof: jzs4 gives disjoint 0/1 sets P, M with equal residues in every gate and |P| - |M| = 2 mod 4,
  so the second count bit differs on P and M (b2_two).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Jzs
import lib.acc.AccJzsAny
namespace LibAccJzsLin
open LibMod (md md_lt md_add md_add_l md_add_r md_add_mul md_of_lt md_mul_r)
open LibAccCoverB (sumN sum_add)
open LibAccTernPar (sum_congr)
open LibAccJzsGates (b2)
open LibAccZ6Jzs (jzs4 sum_cmul)
open LibAccZ6Wit (six four)

theorem b2_two (p m : Nat) (hp : p < 4) (hm : m < 4) (h : md 4 (p + 3 * m) = 2) : Nat.ble 2 p ≠ Nat.ble 2 m := by
  have e : ∀ c, c < 4 → md 4 c = c := fun c hc => md_of_lt four hc
  have e4 : ∀ c, c < 4 → md 4 (c + 4 * 1) = c := fun c hc => by rw [md_add_mul four]; exact e c hc
  have e8 : ∀ c, c < 4 → md 4 (c + 4 * 2) = c := fun c hc => by rw [md_add_mul four]; exact e c hc
  have e12 : ∀ c, c < 4 → md 4 (c + 4 * 3) = c := fun c hc => by rw [md_add_mul four]; exact e c hc
  match p, hp, m, hm with
  | 0, _, 0, _ => exact absurd (h.symm.trans (e 0 (by decide))) (by decide)
  | 0, _, 1, _ => exact absurd (h.symm.trans (e 3 (by decide))) (by decide)
  | 0, _, 2, _ => decide
  | 0, _, 3, _ => exact absurd (h.symm.trans (e8 1 (by decide))) (by decide)
  | 1, _, 0, _ => exact absurd (h.symm.trans (e 1 (by decide))) (by decide)
  | 1, _, 1, _ => exact absurd (h.symm.trans (e4 0 (by decide))) (by decide)
  | 1, _, 2, _ => exact absurd (h.symm.trans (e4 3 (by decide))) (by decide)
  | 1, _, 3, _ => decide
  | 2, _, 0, _ => decide
  | 2, _, 1, _ => exact absurd (h.symm.trans (e4 1 (by decide))) (by decide)
  | 2, _, 2, _ => exact absurd (h.symm.trans (e8 0 (by decide))) (by decide)
  | 2, _, 3, _ => exact absurd (h.symm.trans (e8 3 (by decide))) (by decide)
  | 3, _, 0, _ => exact absurd (h.symm.trans (e 3 (by decide))) (by decide)
  | 3, _, 1, _ => decide
  | 3, _, 2, _ => exact absurd (h.symm.trans (e8 1 (by decide))) (by decide)
  | 3, _, 3, _ => exact absurd (h.symm.trans (e12 0 (by decide))) (by decide)
  | p + 4, hp, _, _ => exact absurd (Nat.lt_of_add_lt_add_right (show p + 4 < 0 + 4 from hp)) (Nat.not_lt_zero p)
  | _, _, m + 4, hm => exact absurd (Nat.lt_of_add_lt_add_right (show m + 4 < 0 + 4 from hm)) (Nat.not_lt_zero m)

theorem le1_l {a b : Nat} (h : a + b ≤ 1) : a ≤ 1 := Nat.le_trans (Nat.le_add_right a b) h
theorem le1_r {a b : Nat} (h : a + b ≤ 1) : b ≤ 1 := Nat.le_trans (Nat.le_add_left b a) h

/-- **bottom_lin.** Any function F of the residues mod 6 of r weighted input sums cannot compute the second count bit
    on n inputs once 2 * 6^r * 15^n < 16^n (written 4^n * (2^n * 2^n)); linear in r, against (r+2)(2r+3) in bottom_sqrt. -/
theorem bottom_lin (n r : Nat) (w : Nat → Nat → Nat) (F : (Nat → Nat) → Bool)
    (hF : ∀ ρ ρ' : Nat → Nat, (∀ j, j < r → ρ j = ρ' j) → F ρ = F ρ')
    (hc : ∀ x : Nat → Nat, (∀ i, x i ≤ 1) → F (fun j => md 6 (sumN (fun i => w j i * x i) n)) = b2 (sumN x n))
    (hn : 2 * 6 ^ r * 15 ^ n < 4 ^ n * (2 ^ n * 2 ^ n)) : False := by
  obtain ⟨P, M, h1, hz, h4⟩ := jzs4 r (fun i t => w t i) n hn
  have hg : ∀ j, j < r → md 6 (sumN (fun i => w j i * P i) n) = md 6 (sumN (fun i => w j i * M i) n) := fun j hj => by
    have z := hz j hj
    rw [sum_congr (fun i => (P i + 5 * M i) * w j i) (fun i => w j i * P i + 5 * (w j i * M i)) n
      (fun i _ => by lib_nat), sum_add, sum_cmul] at z
    generalize sumN (fun i => w j i * P i) n = SP at z ⊢
    generalize sumN (fun i => w j i * M i) n = SM at z ⊢
    rw [← md_add_mul six SP SM, show SP + 6 * SM = (SP + 5 * SM) + SM by lib_nat, ← md_add_l six, z, Nat.zero_add]
  have eP := hc P (fun i => le1_l (h1 i))
  have eM := hc M (fun i => le1_r (h1 i))
  rw [hF _ _ hg, eM] at eP
  rw [sum_add, sum_cmul, ← md_add_r four, ← md_mul_r four, md_add_r four, ← md_add_l four] at h4
  exact b2_two (md 4 (sumN P n)) (md 4 (sumN M n)) (md_lt four _) (md_lt four _) h4 eP.symm

theorem pow16 : ∀ n : Nat, 4 ^ n * (2 ^ n * 2 ^ n) = 16 ^ n
  | 0 => rfl
  | n + 1 => by
    show 4 ^ n * 4 * (2 ^ n * 2 * (2 ^ n * 2)) = 16 ^ n * 16
    rw [← pow16 n]; lib_nat

theorem lt_mul {a b : Nat} (c : Nat) (hc : 0 < c) (h : a < b) : a * c < b * c :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) (show a * c + c ≤ b * c from
    (show a * c + c = (a + 1) * c by lib_nat) ▸ Nat.mul_le_mul_right c h)

theorem base_lt : 2 * 6 ^ 0 * 15 ^ 11 < 16 ^ 11 := by decide
theorem step_le : 6 * 15 ^ 28 ≤ 16 ^ 28 := by decide

theorem pw_add (a m : Nat) : ∀ k : Nat, a ^ (m + k) = a ^ m * a ^ k
  | 0 => (Nat.mul_one _).symm
  | k + 1 => by
    show a ^ (m + k) * a = a ^ m * (a ^ k * a)
    rw [pw_add a m k]; lib_nat

theorem pos15 : 0 < 15 ^ 28 := by decide

theorem rearr (S A C : Nat) : 2 * (S * 6) * (A * C) = (2 * S * A) * (6 * C) := by lib_nat
theorem rearr2 (S A : Nat) : S * (A * 15) = S * A * 15 := by lib_nat

/-- 2 * 6^r * 15^(28 r + 11 + m) < 16^(28 r + 11 + m). -/
theorem gap (r : Nat) : ∀ m : Nat, 2 * 6 ^ r * 15 ^ (28 * r + 11 + m) < 16 ^ (28 * r + 11 + m)
  | 0 => by
    induction r with
    | zero => exact base_lt
    | succ r ih =>
      have ex1 : 28 * (r + 1) + 11 + 0 = (28 * r + 11 + 0) + 28 := by lib_nat
      rw [ex1, pw_add 15, pw_add 16, Nat.pow_succ 6 r]
      have hs := step_le
      have hp := pos15
      generalize 15 ^ 28 = C at hs hp ⊢
      generalize 16 ^ 28 = D at hs ⊢
      generalize 15 ^ (28 * r + 11 + 0) = A at ih ⊢
      generalize 16 ^ (28 * r + 11 + 0) = B at ih ⊢
      generalize 6 ^ r = S at ih ⊢
      rw [rearr S A C]
      exact Nat.lt_of_lt_of_le (lt_mul _ (Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 6 hp)) ih)
        (Nat.mul_le_mul_left _ hs)
  | m + 1 => by
    have ex2 : 28 * r + 11 + (m + 1) = (28 * r + 11 + m) + 1 := by lib_nat
    rw [ex2, Nat.pow_succ, Nat.pow_succ]
    have ih := gap r m
    generalize 15 ^ (28 * r + 11 + m) = A at ih ⊢
    generalize 16 ^ (28 * r + 11 + m) = B at ih ⊢
    generalize 2 * 6 ^ r = S at ih ⊢
    rw [rearr2 S A]
    exact Nat.lt_of_lt_of_le (lt_mul 15 (by decide) ih) (Nat.mul_le_mul_left _ (by decide))

/-- **bottom_lin28.** r bottom MOD_6 gates (any weights, any function above them) cannot compute the second count bit
    on n >= 28 r + 11 inputs. -/
theorem bottom_lin28 (n r : Nat) (w : Nat → Nat → Nat) (F : (Nat → Nat) → Bool)
    (hF : ∀ ρ ρ' : Nat → Nat, (∀ j, j < r → ρ j = ρ' j) → F ρ = F ρ')
    (hc : ∀ x : Nat → Nat, (∀ i, x i ≤ 1) → F (fun j => md 6 (sumN (fun i => w j i * x i) n)) = b2 (sumN x n))
    (hn : 28 * r + 11 ≤ n) : False := by
  obtain ⟨m, hm⟩ := Nat.le.dest hn
  refine bottom_lin n r w F hF hc ?_
  rw [pow16, ← hm]; exact gap r m

end LibAccJzsLin

#print axioms LibAccJzsLin.b2_two
#print axioms LibAccJzsLin.le1_l
#print axioms LibAccJzsLin.le1_r
#print axioms LibAccJzsLin.bottom_lin
#print axioms LibAccJzsLin.pow16
#print axioms LibAccJzsLin.lt_mul
#print axioms LibAccJzsLin.base_lt
#print axioms LibAccJzsLin.step_le
#print axioms LibAccJzsLin.pw_add
#print axioms LibAccJzsLin.pos15
#print axioms LibAccJzsLin.rearr
#print axioms LibAccJzsLin.rearr2
#print axioms LibAccJzsLin.gap
#print axioms LibAccJzsLin.bottom_lin28
