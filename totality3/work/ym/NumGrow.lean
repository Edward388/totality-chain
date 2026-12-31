/-
  ym/NumGrow — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8j): the natural numbers of ym/SliceNum exist, with a
  power of the coupling that does not depend on the box.
    lg_pow  (l + 1)^n ≤ n^n 2^l for n ≥ 1
    pick    **for each box there is C, and for every B ≥ 1 there are numbers which satisfy all the comparisons of SliceNum.slice, with
            128 d (5 Y²)^(2 m) (48 (M + 8)³)³ ≤ C B^28**
  Here S = S₀ B is the bound of the action.  The order d is a multiple of log B, and so is Y; their powers depend on the box and are absorbed in
  one factor B.  C depends on the box.  Natural numbers.  Lean 4 core only, no axioms.
-/
import ym.SliceNum

namespace NumGrow

open BoxNum (pm pmo pmu lt2 ge1 pow2 sc1)
open PsiNum (C2)
open SliceNum (Cn Gn)

/-! ## existence -/

theorem two_ex : ∀ X, 1 ≤ X → ∃ l, 2 ^ l ≤ X ∧ X + 1 ≤ 2 ^ (l + 1)
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => ⟨0, Nat.le_refl 1, Nat.le_refl 2⟩
  | X + 2, _ => by
    obtain ⟨l, h1, h2⟩ := two_ex (X + 1) (Nat.succ_le_succ (Nat.zero_le X))
    cases Nat.lt_or_ge (X + 2) (2 ^ (l + 1)) with
    | inl g => exact ⟨l, Nat.le_trans h1 (Nat.le_succ _), g⟩
    | inr g =>
      refine ⟨l + 1, g, ?_⟩
      have e : X + 2 = 2 ^ (l + 1) := Nat.le_antisymm h2 g
      rw [e]
      show 2 ^ (l + 1) + 1 ≤ 2 ^ (l + 1) * 2
      have o := ge1 2 (by decide) (l + 1)
      exact Nat.le_trans (Nat.add_le_add_left o _) (Nat.le_of_eq (by
        generalize 2 ^ (l + 1) = x
        lib_nat))
/-- a power of 2 between X and 2 X -/
theorem up_ex (X : Nat) (h : 1 ≤ X) : ∃ e, X ≤ 2 ^ e ∧ 2 ^ e ≤ 2 * X := by
  obtain ⟨l, h1, h2⟩ := two_ex X h
  refine ⟨l + 1, Nat.le_trans (Nat.le_succ X) h2, ?_⟩
  show 2 ^ l * 2 ≤ 2 * X
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 h1
theorem div_ex (n : Nat) : ∀ x, ∃ q, q * (n + 1) ≤ x ∧ x + 1 ≤ (q + 1) * (n + 1)
  | 0 => ⟨0, Nat.le_of_eq (Nat.zero_mul _), Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_of_eq (by lib_nat))⟩
  | x + 1 => by
    obtain ⟨q, h1, h2⟩ := div_ex n x
    cases Nat.lt_or_ge (x + 1) ((q + 1) * (n + 1)) with
    | inl g => exact ⟨q, Nat.le_trans h1 (Nat.le_succ x), g⟩
    | inr g =>
      refine ⟨q + 1, g, ?_⟩
      have e : x + 1 = (q + 1) * (n + 1) := Nat.le_antisymm h2 g
      rw [e]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) _) (Nat.le_of_eq (by lib_nat))

/-- **a power of the logarithm is below the number** -/
theorem lg_pow (n l : Nat) : (l + 1) ^ (n + 1) ≤ (n + 1) ^ (n + 1) * 2 ^ l := by
  obtain ⟨q, h1, h2⟩ := div_ex n l
  refine Nat.le_trans (pmo _ _ h2 (n + 1)) ?_
  rw [pmu, Nat.mul_comm]
  refine Nat.mul_le_mul_left _ (Nat.le_trans (pmo _ _ (lt2 q) (n + 1)) ?_)
  rw [← pm]
  exact pow2 _ _ h1

/-! ## numbers below a power of 2^(l+1) -/

/-- x ≤ 2^(k (l+1)) -/
def Po (l k x : Nat) : Prop := x ≤ 2 ^ (k * (l + 1))
theorem po_mu (l k k' x y : Nat) (h : Po l k x) (h' : Po l k' y) : Po l (k + k') (x * y) := by
  refine Nat.le_trans (Nat.mul_le_mul h h') (Nat.le_of_eq ?_)
  rw [← BoxNum.pa]
  exact congrArg (fun q => 2 ^ q) (by lib_nat)
theorem po_pw (l k x : Nat) (h : Po l k x) (n : Nat) : Po l (k * n) (x ^ n) := by
  refine Nat.le_trans (pmo _ _ h n) (Nat.le_of_eq ?_)
  rw [← pm]
  exact congrArg (fun q => 2 ^ q) (by lib_nat)
theorem po_c (l c : Nat) : Po l c c :=
  Nat.le_trans (Nat.le_trans (Nat.le_succ c) (lt2 c)) (pow2 _ _ (Nat.le_mul_of_pos_right c (Nat.succ_le_succ (Nat.zero_le l))))
theorem po_le (l k x y : Nat) (h : x ≤ y) (h' : Po l k y) : Po l k x := Nat.le_trans h h'
theorem po_up (l k k' x : Nat) (h : k ≤ k') (h' : Po l k x) : Po l k' x := Nat.le_trans h' (pow2 _ _ (Nat.mul_le_mul_right _ h))

/-! ## the choice -/

/-- **the numbers of ym/SliceNum** -/
theorem pick (m T S0 P' J : Nat) (T1 : 1 ≤ T) (S01 : 1 ≤ S0) :
    ∃ C, ∀ B, 1 ≤ B → ∃ w e Q' M u M0 d M1 Y, 1 ≤ w ∧ 640 * (S0 * B * T) ≤ w * w ∧ 8 * (S0 * B * T) ≤ 2 ^ e ∧ 0 < Q' ∧ 320 * (T * 2 ^ e * (S0 * B)) ≤ Q' * Q' ∧
      M + 7 = 4 * (Q' * Q') * 2 ^ e ∧ u + 1 = 4 * (w * w) ∧ M0 + 7 = (u + 1) * (12 * (u + 1)) ∧ 8 * (T * 2 ^ e) ≤ 2 ^ (d + 1) ∧ 8 * (Cn M * Gn m J M0) ≤ 2 ^ d ∧
      M1 * (d + 1) ≤ P' * B ∧ 1 ≤ Y ∧ (4 * (w * w) * 4 + 4 * (w * w) * 4 + 1) * P' ≤ Y * (M1 + 1) ∧ 128 * (d * (5 * (Y * Y)) ^ (m + m)) * Cn M ≤ C * B ^ 28 := by
  have ST : 1 ≤ S0 * T := Nat.mul_le_mul S01 T1
  -- the constants
  generalize h1 : 2560 * (S0 * T) = c1
  generalize h2 : 16 * (S0 * T) = c2
  generalize h3 : 1280 * (T * c2 * S0) = c3
  generalize h4 : 4 * c3 * c2 + 1 = c4
  generalize h5 : 12 * (4 * c1 * (4 * c1)) + 1 = c5
  generalize h6 : (48 * (c4 * (c4 * c4))) ^ 3 = c6
  generalize h7 : 96 * (c5 * (c5 * c5)) + 6 = c7
  generalize h8 : 8 * (T * c2) + 1 + (8 + (c6 + 27 + (4 + (c7 * (m + 1) + (c7 * (m + m + 3 + m) + c7 * (m + m + 3 + m)))) * 2 ^ (J + 1))) = K
  have c11 : 1 ≤ c1 := by
    rw [← h1]
    exact Nat.mul_le_mul (show 1 ≤ 2560 by decide) ST
  refine ⟨128 * ((K + 1) * (5 * (33 * c1 * (K + 1) * (33 * c1 * (K + 1)))) ^ (m + m)) * ((m + m + (m + m)) + 1) ^ ((m + m + (m + m)) + 1) * c6, fun B B1 => ?_⟩
  have SB : 1 ≤ S0 * B * T := Nat.mul_le_mul (Nat.mul_le_mul S01 B1) T1
  obtain ⟨l, l1, l2⟩ := two_ex B B1
  have pB : Po l 1 B := by
    show B ≤ 2 ^ (1 * (l + 1))
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_succ B) l2
  obtain ⟨w, w1, hw, hw'⟩ := BallNum.sq_ex (640 * (S0 * B * T)) (Nat.mul_le_mul (show 1 ≤ 640 by decide) SB)
  have bw : w * w ≤ c1 * B := by
    refine Nat.le_trans hw' (Nat.le_of_eq ?_)
    rw [← h1]
    show _ = 4 * 640 * (S0 * T) * B
    generalize (4 : Nat) = z
    generalize (640 : Nat) = z'
    lib_nat
  obtain ⟨e, he, he'⟩ := up_ex (8 * (S0 * B * T)) (Nat.mul_le_mul (show 1 ≤ 8 by decide) SB)
  have be : 2 ^ e ≤ c2 * B := by
    refine Nat.le_trans he' (Nat.le_of_eq ?_)
    rw [← h2]
    show _ = 2 * 8 * (S0 * T) * B
    generalize (2 : Nat) = z
    generalize (8 : Nat) = z'
    lib_nat
  have e8 : 8 ≤ 2 ^ e := Nat.le_trans (Nat.mul_le_mul_left 8 SB) he
  have e1 : 1 ≤ 2 ^ e := Nat.le_trans (by decide) e8
  obtain ⟨Q', Q1, hQ, hQ'⟩ := BallNum.sq_ex (320 * (T * 2 ^ e * (S0 * B))) (Nat.mul_le_mul (show 1 ≤ 320 by decide) (Nat.mul_le_mul (Nat.mul_le_mul T1 e1) (Nat.mul_le_mul S01 B1)))
  have bQ : Q' * Q' ≤ c3 * (B * B) := by
    refine Nat.le_trans hQ' (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 320 (Nat.mul_le_mul_right (S0 * B) (Nat.mul_le_mul_left T be)))) (Nat.le_of_eq ?_))
    rw [← h3]
    show _ = 4 * 320 * (T * c2 * S0) * (B * B)
    generalize (4 : Nat) = z
    generalize (320 : Nat) = z'
    lib_nat
  have m7 : 7 ≤ 4 * (Q' * Q') * 2 ^ e := Nat.le_trans (show 7 ≤ 4 * (1 * 1) * 8 by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul Q1 Q1)) e8)
  obtain ⟨M, hM⟩ := ConcHalf.le_ex 7 _ m7
  have hM' : M + 7 = 4 * (Q' * Q') * 2 ^ e := (Nat.add_comm M 7).trans hM.symm
  have B3 : 1 ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul B1 B1) B1
  have bM : M + 8 ≤ c4 * (B * B * B) := by
    show M + 7 + 1 ≤ _
    rw [hM', ← h4]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 4 bQ) be) 1) (Nat.le_trans (Nat.le_of_eq ?_) (sc1 (4 * c3 * c2) (B * B * B) B3))
    generalize (4 : Nat) = z
    lib_nat
  have b27 : B * B * B * (B * B * B * (B * B * B)) = B ^ 9 := by
    show _ = 1 * B * B * B * B * B * B * B * B * B
    lib_nat
  have bC : Cn M ≤ c6 * B ^ 27 := by
    unfold Cn
    refine Nat.le_trans (pmo _ _ (Nat.mul_le_mul_left 48 (Nat.mul_le_mul bM (Nat.mul_le_mul bM bM))) 3) (Nat.le_of_eq ?_)
    have x : 48 * (c4 * (B * B * B) * (c4 * (B * B * B) * (c4 * (B * B * B)))) = 48 * (c4 * (c4 * c4)) * (B * B * B * (B * B * B * (B * B * B))) := by
      generalize (48 : Nat) = z
      lib_nat
    rw [x, b27, pmu, h6, ← pm]
  have w4 : 1 ≤ 4 * (w * w) := Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.mul_le_mul w1 w1)
  obtain ⟨u, hu⟩ := ConcHalf.le_ex 1 _ w4
  have hu' : u + 1 = 4 * (w * w) := (Nat.add_comm u 1).trans hu.symm
  have m07 : 7 ≤ (u + 1) * (12 * (u + 1)) := by
    rw [hu']
    exact Nat.le_trans (show 7 ≤ 1 * (12 * 1) by decide) (Nat.mul_le_mul w4 (Nat.mul_le_mul_left 12 w4))
  obtain ⟨M0, hM0⟩ := ConcHalf.le_ex 7 _ m07
  have hM0' : M0 + 7 = (u + 1) * (12 * (u + 1)) := (Nat.add_comm M0 7).trans hM0.symm
  have bu : u + 1 ≤ 4 * c1 * B := by
    rw [hu']
    refine Nat.le_trans (Nat.mul_le_mul_left 4 bw) (Nat.le_of_eq ?_)
    generalize (4 : Nat) = z
    lib_nat
  have bM0 : M0 + 8 ≤ c5 * (B * B) := by
    show M0 + 7 + 1 ≤ _
    rw [hM0', ← h5]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul bu (Nat.mul_le_mul_left 12 bu)) 1) (Nat.le_trans (Nat.le_of_eq ?_) (sc1 _ (B * B) (Nat.mul_le_mul B1 B1)))
    generalize (4 : Nat) = z
    generalize (12 : Nat) = z'
    lib_nat
  -- the order of truncation
  have pB2 : Po l 2 (B * B) := po_mu l 1 1 B B pB pB
  have pC2 : Po l c7 (C2 M0) := by
    unfold C2
    refine po_le l _ _ (96 * (c5 * (c5 * c5)) * (B * B * (B * B * (B * B)))) (Nat.le_trans (Nat.mul_le_mul_left 96 (Nat.mul_le_mul bM0 (Nat.mul_le_mul bM0 bM0))) (Nat.le_of_eq ?_)) ?_
    · generalize (96 : Nat) = z
      lib_nat
    · rw [← h7]
      exact po_mu l _ 6 _ _ (po_c l _) (po_mu l 2 4 _ _ pB2 (po_mu l 2 2 _ _ pB2 pB2))
  have pG : Po l ((4 + (c7 * (m + 1) + (c7 * (m + m + 3 + m) + c7 * (m + m + 3 + m)))) * 2 ^ (J + 1)) (Gn m J M0) := by
    unfold Gn
    exact po_pw l _ _ (po_mu l 4 _ 4 _ (po_c l 4) (po_mu l _ _ _ _ (po_pw l _ _ pC2 _) (po_mu l _ _ _ _ (po_pw l _ _ pC2 _) (po_pw l _ _ pC2 _)))) _
  have pC : Po l (c6 + 27) (Cn M) := po_le l _ _ _ bC (po_mu l _ 27 _ _ (po_c l _) (po_pw l 1 _ pB 27))
  have p2 := po_mu l 8 _ 8 _ (po_c l 8) (po_mu l _ _ _ _ pC pG)
  have p1 : Po l (8 * (T * c2) + 1) (8 * (T * 2 ^ e)) := by
    refine po_le l _ _ (8 * (T * c2) * B) (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left T be)) (Nat.le_of_eq ?_)) (po_mu l _ 1 _ _ (po_c l _) pB)
    generalize (8 : Nat) = z
    lib_nat
  have q1 : 8 * (T * 2 ^ e) ≤ 2 ^ (K * (l + 1)) := po_up l _ K _ (by
    rw [← h8]
    exact Nat.le_add_right _ _) p1
  have q2 : 8 * (Cn M * Gn m J M0) ≤ 2 ^ (K * (l + 1)) := po_up l _ K _ (by
    rw [← h8]
    exact Nat.le_add_left _ _) p2
  obtain ⟨M1, hM1, hM1'⟩ := div_ex (K * (l + 1)) (P' * B)
  have d1 : K * (l + 1) + 1 ≤ (K + 1) * (l + 1) := by
    refine Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le l)) _) (Nat.le_of_eq (by lib_nat))
  refine ⟨w, e, Q', M, u, M0, K * (l + 1), M1, 33 * c1 * (K * (l + 1) + 1), w1, hw, he, Q1, hQ, hM', hu', hM0', Nat.le_trans q1 (pow2 _ _ (Nat.le_succ _)), q2, hM1,
    Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 33 by decide) c11) (Nat.succ_le_succ (Nat.zero_le _)), ?_, ?_⟩
  · have a1 : 4 * (w * w) * 4 + 4 * (w * w) * 4 + 1 ≤ 33 * (w * w) := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (sc1 32 (w * w) (Nat.mul_le_mul w1 w1))
      show _ = (4 * 4 + 4 * 4) * (w * w) + 1
      generalize (4 : Nat) = z
      lib_nat
    refine Nat.le_trans (Nat.mul_le_mul_right P' (Nat.le_trans a1 (Nat.mul_le_mul_left 33 bw))) ?_
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left (33 * c1) (Nat.le_trans (Nat.le_succ _) hM1')) (Nat.le_of_eq ?_))
    · generalize (33 : Nat) = z
      lib_nat
    · generalize (33 : Nat) = z
      generalize K * (l + 1) + 1 = z'
      lib_nat
  · have y1 : 33 * c1 * (K * (l + 1) + 1) ≤ 33 * c1 * (K + 1) * (l + 1) := Nat.le_trans (Nat.mul_le_mul_left _ d1) (Nat.le_of_eq (by
      generalize 33 * c1 = z
      lib_nat))
    generalize 33 * c1 * (K + 1) = y at y1 ⊢
    generalize 33 * c1 * (K * (l + 1) + 1) = Y at y1 ⊢
    have y2 : 5 * (Y * Y) ≤ 5 * (y * y) * ((l + 1) * (l + 1)) := Nat.le_trans (Nat.mul_le_mul_left 5 (Nat.mul_le_mul y1 y1)) (Nat.le_of_eq (by
      generalize (5 : Nat) = z
      lib_nat))
    have y3 : (5 * (Y * Y)) ^ (m + m) ≤ (5 * (y * y)) ^ (m + m) * (l + 1) ^ (m + m + (m + m)) := by
      refine Nat.le_trans (pmo _ _ y2 _) (Nat.le_of_eq ?_)
      rw [pmu (5 * (y * y)) _, pmu (l + 1) (l + 1), BoxNum.pa (l + 1) (m + m) (m + m)]
    have y4 : K * (l + 1) * (5 * (Y * Y)) ^ (m + m) ≤ (K + 1) * (5 * (y * y)) ^ (m + m) * (l + 1) ^ (m + m + (m + m) + 1) := by
      refine Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) d1) y3) (Nat.le_of_eq ?_)
      show _ = _ * ((l + 1) ^ (m + m + (m + m)) * (l + 1))
      generalize (l + 1) ^ (m + m + (m + m)) = x1
      generalize (5 * (y * y)) ^ (m + m) = x2
      lib_nat
    have y5 := Nat.le_trans y4 (Nat.mul_le_mul_left ((K + 1) * (5 * (y * y)) ^ (m + m)) (Nat.le_trans (lg_pow (m + m + (m + m)) l) (Nat.mul_le_mul_left _ l1)))
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 y5) bC) (Nat.le_of_eq ?_)
    show _ = _ * (B ^ 27 * B)
    generalize B ^ 27 = x1
    generalize (5 * (y * y)) ^ (m + m) = x2
    generalize (m + m + (m + m) + 1) ^ (m + m + (m + m) + 1) = x3
    generalize (128 : Nat) = z
    lib_nat

end NumGrow

#print axioms NumGrow.lg_pow
#print axioms NumGrow.pick
