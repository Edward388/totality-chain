/-
  lib/SU2LevelOdd.lean — T46 shared library: at odd level k = 2p + 1 the SU(2) fusion ring is the product of its
  even-label part and the group of order two (lib/SU2LevelRing, lib/SU2LevelCur, lib/SU2LevelEven).
    sf p a b c     fus k (2a) (2b) (2c), the even-label coefficients (a, b, c ≤ p)
    sf_comm, sf_swap, sf_unit, sf_assoc    commutative associative ring with unit
    label          every j ≤ k is 2a or k − 2a with a ≤ p
    odd_label      n + 2c = k  ->  n is odd
    fus_011, fus_110    one or two labels replaced: with i + 2a = j + 2b = n + 2c = k,
                   fus k (2a) j n = sf p a b c,  fus k i j (2c) = sf p a b c
    fus_001, fus_111    fus k (2a) (2b) n = 0,  fus k i j n = 0
    so3_check      the golden ring at level 3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelEven

namespace LibSU2LevelOdd
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelSym LibSU2LevelCur
  LibSU2LevelLow LibSU2LevelEven

/-- Even-label fusion coefficients at level 2p + 1. -/
def sf (p a b c : Nat) : Nat := fus (p + p + 1) (a + a) (b + b) (c + c)

theorem sf_comm (p a b c : Nat) : sf p a b c = sf p b a c := fus_comm _ _ _ _

theorem sf_swap (p a b c : Nat) : sf p a b c = sf p a c b := fus_swap _ _ _ _

theorem sf_unit (p a c : Nat) (ha : a ≤ p) (hc : c ≤ p) : sf p a 0 c = dl a c :=
  (fus_unit (p + p + 1) (a + a) (c + c) (dbl_le p a ha) (dbl_le p c hc)).trans (LibSU2LevelRow.dl_dbl a c)

/-- **The even labels form an associative ring of their own.** -/
theorem sf_assoc (p a b c d : Nat) (ha : a ≤ p) (hb : b ≤ p) (hc : c ≤ p) (hd : d ≤ p) :
    sN (fun e => sf p a b e * sf p e c d) (p + 1) = sN (fun e => sf p b c e * sf p a e d) (p + 1) := by
  have l : sN (fun e => sf p a b e * sf p e c d) (p + 1) = F4 (p + p + 1) (a + a) (b + b) (c + c) (d + d) :=
    (F4_even p a b (c + c) (d + d)).symm
  have r : sN (fun e => sf p b c e * sf p a e d) (p + 1) = F4 (p + p + 1) (b + b) (c + c) (a + a) (d + d) :=
    (sN_congr _ _ (fun e => by rw [sf_comm p a e d]; rfl) (p + 1)).trans (F4_even p b c (a + a) (d + d)).symm
  rw [l, r]
  refine (fus_assoc (p + p + 1) (a + a) (b + b) (c + c) (d + d) (dbl_le p a ha) (dbl_le p b hb) (dbl_le p c hc) (dbl_le p d hd)).trans ?_
  exact sN_congr _ _ (fun l => by rw [fus_comm _ (a + a) l (d + d)]) _

/-- **Every label is even or the complement of an even one.** -/
theorem label (p j : Nat) (hj : j ≤ p + p + 1) : ∃ a, a ≤ p ∧ (j = a + a ∨ j + (a + a) = p + p + 1) := by
  match parity j with
  | Or.inl ⟨a, e⟩ =>
    refine ⟨a, ?_, Or.inl e⟩
    match Nat.lt_or_ge p a with
    | Or.inr h => exact h
    | Or.inl h =>
      rw [e] at hj
      exact absurd (Nat.le_trans (show p + p + 2 ≤ a + a by
        rw [show p + p + 2 = p + 1 + (p + 1) by lib_nat]; exact Nat.add_le_add h h) hj) (Nat.not_succ_le_self _)
  | Or.inr ⟨a, e⟩ =>
    rw [e] at hj
    have h2 : a + a ≤ p + p := Nat.le_of_succ_le_succ hj
    have h : a ≤ p := by
      match Nat.lt_or_ge p a with
      | Or.inr h => exact h
      | Or.inl h => exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add h h) h2) (Nat.lt_irrefl _)
    match Nat.le.dest h with
    | ⟨b, hb⟩ =>
      refine ⟨b, ?_, Or.inr ?_⟩
      · rw [← hb]; exact Nat.le_add_left b a
      · rw [e, ← hb]; lib_nat

theorem odd_label (p c n : Nat) (h : n + (c + c) = p + p + 1) : ∃ q, n = q + q + 1 := by
  match parity n with
  | Or.inr x => exact x
  | Or.inl ⟨q, e⟩ =>
    exact absurd (show q + c + (q + c) = p + p + 1 by rw [← h, e]; lib_nat) (even_ne_odd _ _)

/-- **Second and third label replaced by their complements.** -/
theorem fus_011 (p a b c j n : Nat) (ha : a ≤ p) (hj : j + (b + b) = p + p + 1) (hn : n + (c + c) = p + p + 1) :
    fus (p + p + 1) (a + a) j n = sf p a b c := by
  rw [fus_comm, fus_current (p + p + 1) j (b + b) (a + a) n (c + c) hj (dbl_le p a ha) hn]
  exact sf_comm p b a c

/-- **First and second label replaced by their complements.** -/
theorem fus_110 (p a b c i j : Nat) (hc : c ≤ p) (hi : i + (a + a) = p + p + 1) (hj : j + (b + b) = p + p + 1) :
    fus (p + p + 1) i j (c + c) = sf p a b c := by
  rw [fus_swap, fus_current (p + p + 1) i (a + a) (c + c) j (b + b) hi (dbl_le p c hc) hj]
  exact sf_swap p a c b

theorem fus_001 (p a b c n : Nat) (hn : n + (c + c) = p + p + 1) : fus (p + p + 1) (a + a) (b + b) n = 0 := by
  match odd_label p c n hn with
  | ⟨q, e⟩ => exact fus_of_zero _ _ _ _ (cg_odd (a + a) (b + b) n (a + b + q) (by rw [e]; lib_nat))

theorem fus_111 (p a b c i j n : Nat) (hi : i + (a + a) = p + p + 1) (hj : j + (b + b) = p + p + 1) (hn : n + (c + c) = p + p + 1) :
    fus (p + p + 1) i j n = 0 := by
  match odd_label p a i hi, odd_label p b j hj, odd_label p c n hn with
  | ⟨q, e⟩, ⟨s, f⟩, ⟨t, g⟩ => exact fus_of_zero _ _ _ _ (cg_odd i j n (q + s + t + 1) (by rw [e, f, g]; lib_nat))

/-- **The golden ring at level 3: x^2 = 1 + x for x = chi_2.** -/
theorem so3_check : sf 1 1 1 0 = 1 ∧ sf 1 1 1 1 = 1 ∧ sf 1 0 1 1 = 1 ∧ sf 1 0 0 1 = 0 ∧ sf 2 2 2 2 = 0 ∧ sf 2 1 2 2 = 1 := by decide

end LibSU2LevelOdd

#print axioms LibSU2LevelOdd.sf_comm
#print axioms LibSU2LevelOdd.sf_swap
#print axioms LibSU2LevelOdd.sf_unit
#print axioms LibSU2LevelOdd.sf_assoc
#print axioms LibSU2LevelOdd.label
#print axioms LibSU2LevelOdd.odd_label
#print axioms LibSU2LevelOdd.fus_011
#print axioms LibSU2LevelOdd.fus_110
#print axioms LibSU2LevelOdd.fus_001
#print axioms LibSU2LevelOdd.fus_111
#print axioms LibSU2LevelOdd.so3_check
