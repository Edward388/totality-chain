/-
  lib/NewtonSmall.lean — T46 shared library: Newton's inequalities for every k when n ≤ 11.

    ni_k1 … ni_k5      Newton at k = 1 … 5 (all lengths) in the NI form (from newton_k1 … newton_k5)
    ni_rev             Newton at k = n − 1 … n − 5 for every list (NewtonRevZ.rev_all)
    ni_small           a ≤ 4 ∨ b ≤ 5 ⇒ NI a b l: (a+1)(a+2)(b+1) e_a e_{a+2} ≤ (a+1)² b e_{a+1}²  for |l| = a + 1 + b
    newton_le11        every k for every list of length n ≤ 11
  Over an ordered commutative ring with 1 ≠ 0 and a decidable zero test. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonRevZ
import lib.NewtonK3
import lib.NewtonK4
import lib.NewtonK5

namespace LibNewtonSmall
open DetChain LibRing YMChain LibNewton LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK4Prep LibNewtonK5Prep
  LibEsymRev LibPascalLC LibNewtonRev LibNewtonRevZ

variable {R : Type} (K : CRing R) (O : ORing K)

theorem ni_k1 (m : Nat) (l : List R) (hl : l.length = 0 + 1 + m) : NI K O 0 m l := by
  have h := newton_k1 K O m l (hl.trans (Nat.add_comm 1 m))
  rw [s1_esym, e2_esym] at h
  unfold NI; rw [esym_zero]
  change O.le (K.mul (K.mul (K.mul (castN K 1) (castN K 2)) (castN K (m + 1))) (K.mul K.one (esym K l 2)))
    (K.mul (K.mul (K.mul (castN K 1) (castN K 1)) (castN K m)) (K.mul (esym K l 1) (esym K l 1)))
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem ni_k2 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = 1 + 1 + m) : NI K O 1 m l := by
  have h := newton_k2 K O h10 m l (hl.trans (Nat.add_comm 2 m))
  rw [s1_esym, e2_esym, e3_esym] at h
  have h' := O.mul_le_mul_right _ _ (castN K 2) h (LibLCHeat.castN_nonneg K O 2)
  unfold NI
  change O.le (K.mul (K.mul (K.mul (castN K 2) (castN K 3)) (K.add K.one (castN K m))) (K.mul (esym K l 1) (esym K l 3)))
    (K.mul (K.mul (K.mul (castN K 2) (castN K 2)) (castN K m)) (K.mul (esym K l 2) (esym K l 2)))
  exact congr_le K O (by lib_ring) (by lib_ring) h'

theorem ni_k3 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = 2 + 1 + m) : NI K O 2 m l := by
  have h := LibNewtonK3.newton_k3 K O h10 m l (hl.trans (Nat.add_comm 3 m))
  rw [e2_esym, e3_esym, e4_esym] at h
  unfold NI
  change O.le (K.mul (K.mul (K.mul (castN K 3) (castN K 4)) (K.add K.one (castN K m))) (K.mul (esym K l 2) (esym K l 4)))
    (K.mul (K.mul (K.mul (castN K 3) (castN K 3)) (castN K m)) (K.mul (esym K l 3) (esym K l 3)))
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem ni_k4 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = 3 + 1 + m) : NI K O 3 m l := by
  have h := LibNewtonK4.newton_k4 K O h10 m l (hl.trans (Nat.add_comm 4 m))
  rw [e3_esym, e4_esym, e5_esym] at h
  unfold NI
  change O.le (K.mul (K.mul (K.mul (castN K 4) (castN K 5)) (K.add K.one (castN K m))) (K.mul (esym K l 3) (esym K l 5)))
    (K.mul (K.mul (K.mul (castN K 4) (castN K 4)) (castN K m)) (K.mul (esym K l 4) (esym K l 4)))
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem ni_k5 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = 4 + 1 + m) : NI K O 4 m l := by
  have h := LibNewtonK5.newton_k5 K O h10 m l (hl.trans (Nat.add_comm 5 m))
  rw [e4_esym, e5_esym, e6_esym] at h
  unfold NI
  change O.le (K.mul (K.mul (K.mul (castN K 5) (castN K 6)) (K.add K.one (castN K m))) (K.mul (esym K l 4) (esym K l 6)))
    (K.mul (K.mul (K.mul (castN K 5) (castN K 5)) (castN K m)) (K.mul (esym K l 5) (esym K l 5)))
  exact congr_le K O (by lib_ring) (by lib_ring) h

/-- Newton at k = j + 1 ≤ 5 for every list. -/
theorem ni_low (h10 : K.one ≠ K.zero) : ∀ j, j ≤ 4 → ∀ m (l : List R), l.length = j + 1 + m → NI K O j m l
  | 0, _, m, l, hl => ni_k1 K O m l hl
  | 1, _, m, l, hl => ni_k2 K O h10 m l hl
  | 2, _, m, l, hl => ni_k3 K O h10 m l hl
  | 3, _, m, l, hl => ni_k4 K O h10 m l hl
  | 4, _, m, l, hl => ni_k5 K O h10 m l hl
  | j + 5, hj, _, _, _ => absurd hj (by
      intro h
      exact Nat.not_succ_le_self 4 (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left 4 j) (Nat.le_refl _))) h))

/-- Newton at k = n − 1 … n − 5 for every list. -/
theorem ni_rev (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) :
    ∀ j, j ≤ 4 → ∀ m' (x : List R), x.length = j + 1 + (m' + 1) → NI K O m' (j + 1) x :=
  rev_all K O hdec h10 4 (ni_low K O h10)

/-- **Newton's inequality when k ≤ 5 or n − k ≤ 5**: for |l| = a + 1 + b (k = a + 1),
    (a+1)(a+2)(b+1) e_a e_{a+2} ≤ (a+1)² b e_{a+1}². -/
theorem ni_small (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (a b : Nat) (h : a ≤ 4 ∨ b ≤ 5)
    (l : List R) (hl : l.length = a + 1 + b) : NI K O a b l := by
  rcases h with ha | hb
  · exact ni_low K O h10 a ha b l hl
  · cases b with
    | zero => exact ni_top K O a l hl
    | succ j => exact ni_rev K O hdec h10 j (Nat.le_of_succ_le_succ hb) a l (hl.trans (Nat.add_comm (a + 1) (j + 1)))

theorem cancel_l : ∀ c b d : Nat, c + b ≤ c + d → b ≤ d
  | 0, b, d, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | c + 1, b, d, h => cancel_l c b d (Nat.le_of_succ_le_succ (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

theorem split11 (a b : Nat) (hn : a + 1 + b ≤ 11) : a ≤ 4 ∨ b ≤ 5 := by
  rcases Nat.lt_or_ge a 5 with ha | ha
  · exact Or.inl (Nat.le_of_lt_succ ha)
  · refine Or.inr (cancel_l 6 b 5 (Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ ha) b) hn))

/-- **Newton's inequalities for every k when n ≤ 11.** -/
theorem newton_le11 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (a b : Nat) (hn : a + 1 + b ≤ 11)
    (l : List R) (hl : l.length = a + 1 + b) : NI K O a b l :=
  ni_small K O hdec h10 a b (split11 a b hn) l hl

end LibNewtonSmall

#print axioms LibNewtonSmall.ni_k1
#print axioms LibNewtonSmall.ni_k5
#print axioms LibNewtonSmall.ni_low
#print axioms LibNewtonSmall.ni_rev
#print axioms LibNewtonSmall.ni_small
#print axioms LibNewtonSmall.newton_le11

#print axioms LibNewtonSmall.ni_k2
#print axioms LibNewtonSmall.ni_k3
#print axioms LibNewtonSmall.ni_k4
#print axioms LibNewtonSmall.cancel_l
#print axioms LibNewtonSmall.split11
