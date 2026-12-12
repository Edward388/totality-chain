/-
  DefectChain.lean
  The defect count l0 and the binomial identities it uses, for every l
  (links 47-48).

  Lean 4 core plus FTAChain and FrobChain (the Pascal binomial `C` and the
  finite sums `sumTo`). Proofs are hand-written terms and plain rewriting;
  no omega / simp / ring / decide / norm_num / linarith.

  Proved here:
    ceilHalf_even, ceilHalf_odd   ⌈n/2⌉ on even and odd n
    l0_even, l0_odd               closed forms of l0
    sum_C                         Σ_{i ≤ l} C l i = 2^l
    sum_C_long                    the same with any number of extra terms
    even_eq_odd                   l ≥ 1: Σ_{i even} C l i = Σ_{i odd} C l i
    C_symm                        i ≤ l: C l i = C l (l - i)
-/
import FrobChain

namespace DefectChain
open FTAChain FrobChain

/-! ## l0 -/

/-- `⌈n / 2⌉`. -/
def ceilHalf : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => ceilHalf n + 1

/-- `l0(r1, r2, n) = r1 * (⌈n/2⌉ - 1) + r2 * (n - 1)`. -/
def l0 (r1 r2 n : Nat) : Nat := r1 * (ceilHalf n - 1) + r2 * (n - 1)

theorem ceilHalf_even : ∀ k : Nat, ceilHalf (k + k) = k
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc (k + 1) k 1, Nat.add_right_comm k 1 k]
    show ceilHalf (k + k) + 1 = k + 1
    rw [ceilHalf_even k]

theorem ceilHalf_odd : ∀ k : Nat, ceilHalf (k + k + 1) = k + 1
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc (k + 1) k 1, Nat.add_right_comm k 1 k]
    show ceilHalf (k + k + 1) + 1 = k + 1 + 1
    rw [ceilHalf_odd k]

/-- For `n = 2k + 2`: `l0 = r1 * k + r2 * (2k + 1)`. -/
theorem l0_even (r1 r2 k : Nat) : l0 r1 r2 (k + 1 + (k + 1)) = r1 * k + r2 * (k + k + 1) := by
  show r1 * (ceilHalf (k + 1 + (k + 1)) - 1) + r2 * (k + 1 + (k + 1) - 1) = _
  rw [ceilHalf_even (k + 1), Nat.add_right_comm k 1 (k + 1)]
  rfl

/-- For `n = 2k + 1`: `l0 = r1 * k + r2 * (2k)`. -/
theorem l0_odd (r1 r2 k : Nat) : l0 r1 r2 (k + k + 1) = r1 * k + r2 * (k + k) := by
  show r1 * (ceilHalf (k + k + 1) - 1) + r2 * (k + k + 1 - 1) = _
  rw [ceilHalf_odd k]
  rfl

theorem l0_values : l0 3 5 1 = 0 ∧ l0 3 5 4 = 18 ∧ l0 2 1 7 = 12 := ⟨rfl, rfl, rfl⟩

/-! ## Σ_i C l i = 2^l -/

theorem sum_C (l : Nat) : sumTo (l + 1) (C l) = 2 ^ l := by
  have hb := binom 1 1 l
  have e : sumTo (l + 1) (fun k => C l k * 1 ^ k * 1 ^ (l - k)) = sumTo (l + 1) (C l) :=
    sum_ext _ _ _ (fun k _ => by rw [Nat.one_pow, Nat.one_pow, Nat.mul_one, Nat.mul_one])
  rw [e] at hb
  exact hb.symm

/-- Extra terms past `l` add nothing. -/
theorem sum_C_long (l : Nat) : ∀ k : Nat, sumTo (l + 1 + k) (C l) = 2 ^ l
  | 0 => sum_C l
  | k + 1 => by
    show sumTo (l + 1 + k) (C l) + C l (l + 1 + k) = 2 ^ l
    rw [sum_C_long l k, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc, C_gt l k, Nat.add_zero]

/-! ## Even and odd halves -/

/-- Summing in pairs. -/
theorem sum_pairs (f : Nat → Nat) : ∀ m : Nat,
    sumTo (m + m) f = sumTo m (fun j => f (j + j) + f (j + j + 1))
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc (m + 1) m 1, Nat.add_right_comm m 1 m]
    show sumTo (m + m) f + f (m + m) + f (m + m + 1)
      = sumTo m (fun j => f (j + j) + f (j + j + 1)) + (f (m + m) + f (m + m + 1))
    rw [sum_pairs f m, Nat.add_assoc]

/-- `Σ_{j ≤ l} C l (2j)`. -/
def evenSum (l : Nat) : Nat := sumTo (l + 1) (fun j => C l (j + j))

/-- `Σ_{j ≤ l} C l (2j + 1)`. -/
def oddSum (l : Nat) : Nat := sumTo (l + 1) (fun j => C l (j + j + 1))

theorem le_two_mul (l : Nat) : ∀ m : Nat, ∃ k, l + 1 + k = l + 1 + m + (l + 1 + m)
  | m => ⟨m + (l + 1 + m), (Nat.add_assoc _ _ _).symm⟩

theorem oddSum_succ (l : Nat) : oddSum (l + 1) = 2 ^ l := by
  show sumTo (l + 1 + 1) (fun j => C (l + 1) (j + j + 1)) = 2 ^ l
  have e : sumTo (l + 1 + 1) (fun j => C (l + 1) (j + j + 1))
      = sumTo (l + 1 + 1) (fun j => C l (j + j) + C l (j + j + 1)) :=
    sum_ext _ _ _ (fun j _ => rfl)
  rw [e, ← sum_pairs]
  have ⟨k, hk⟩ := le_two_mul l 1
  rw [← hk]
  exact sum_C_long l k

theorem evenSum_succ (l : Nat) : evenSum (l + 1) = 2 ^ l := by
  show sumTo (l + 1 + 1) (fun j => C (l + 1) (j + j)) = 2 ^ l
  rw [sum_shift]
  have e : sumTo (l + 1) (fun j => C (l + 1) (j + 1 + (j + 1)))
      = sumTo (l + 1) (fun j => C l (j + 1 + j) + C l (j + 1 + j + 1)) :=
    sum_ext _ _ _ (fun j _ => rfl)
  have e2 : sumTo (l + 1) (fun j => C l (j + 1 + j) + C l (j + 1 + j + 1))
      = sumTo (l + 1) (fun j => C l (j + j + 1) + C l (j + j + 1 + 1)) :=
    sum_ext _ _ _ (fun j _ => by rw [Nat.add_right_comm j 1 j])
  rw [e, e2]
  have e3 := sum_pairs (fun i => C l (i + 1)) (l + 1)
  rw [← e3]
  show C (l + 1) 0 + sumTo (l + 1 + (l + 1)) (fun i => C l (i + 1)) = 2 ^ l
  rw [show C (l + 1) 0 = C l 0 from (C_zero_right (l + 1)).trans (C_zero_right l).symm,
    ← sum_shift (l + 1 + (l + 1)) (C l)]
  rw [Nat.add_assoc (l + 1) (l + 1) 1]
  exact sum_C_long l (l + 1 + 1)

/-- **For l ≥ 1, the even binomials and the odd binomials have the same sum**
    (in natural numbers, without signs). -/
theorem even_eq_odd (l : Nat) (hl : 1 ≤ l) : evenSum l = oddSum l :=
  match l, hl with
  | 0, hl => absurd hl (Nat.not_succ_le_zero 0)
  | l + 1, _ => (evenSum_succ l).trans (oddSum_succ l).symm

theorem even_odd_values : evenSum 5 = 16 ∧ oddSum 5 = 16 ∧ evenSum 0 = 1 ∧ oddSum 0 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Symmetry -/

theorem C_symm_add : ∀ (n a b : Nat), a + b = n → C n a = C n b
  | 0, 0, 0, _ => rfl
  | 0, a + 1, b, h => absurd ((Nat.add_right_comm a 1 b).symm.trans h) (succ_ne_zero' _)
  | 0, 0, b + 1, h => absurd h (succ_ne_zero' _)
  | n + 1, 0, b, h => by
    rw [nzero_add] at h
    rw [h, C_zero_right, C_self]
  | n + 1, a + 1, 0, h => by
    have h' : a + 1 = n + 1 := h
    rw [h', C_zero_right, C_self]
  | n + 1, a + 1, b + 1, h => by
    have h' : a + b + 1 = n := (Nat.add_right_comm a 1 b).symm.trans (@succ_inj' (a + 1 + b) n h)
    show C n a + C n (a + 1) = C n b + C n (b + 1)
    rw [C_symm_add n a (b + 1) h', C_symm_add n (a + 1) b (by rw [Nat.add_right_comm a 1 b]; exact h')]
    exact Nat.add_comm _ _

theorem add_sub_of_le'' : ∀ (a b : Nat), a ≤ b → a + (b - a) = b
  | 0, b, _ => by rw [nzero_add]; rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_right_comm]
    exact congrArg Nat.succ (add_sub_of_le'' a b (Nat.le_of_succ_le_succ h))

/-- **Symmetry.** `i ≤ l → C l i = C l (l - i)`. -/
theorem C_symm (l i : Nat) (h : i ≤ l) : C l i = C l (l - i) :=
  C_symm_add l i (l - i) (add_sub_of_le'' i l h)

end DefectChain

#print axioms DefectChain.ceilHalf_even
#print axioms DefectChain.ceilHalf_odd
#print axioms DefectChain.l0_even
#print axioms DefectChain.l0_odd
#print axioms DefectChain.l0_values
#print axioms DefectChain.sum_C
#print axioms DefectChain.sum_C_long
#print axioms DefectChain.sum_pairs
#print axioms DefectChain.le_two_mul
#print axioms DefectChain.oddSum_succ
#print axioms DefectChain.evenSum_succ
#print axioms DefectChain.even_eq_odd
#print axioms DefectChain.even_odd_values
#print axioms DefectChain.C_symm_add
#print axioms DefectChain.add_sub_of_le''
#print axioms DefectChain.C_symm
