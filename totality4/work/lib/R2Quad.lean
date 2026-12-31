/-
  lib/R2Quad.lean — T46 shared library (G1515e, Jacobi's two-square formula): r₂(n) = 4·Q(n) and r₂(n) = 4 Σ_{d∣n} χ₋₄(d).

  Box coordinates X = x + n, Y = y + n ∈ [0, 2n] (LibGaussBox.R2).  The solutions ≠ (0, 0) split into four quarter classes,
  each carried onto the quarter plane {a ≥ 1, b ≥ 0} by a rotation:
    C1: x ≥ 1, y ≥ 0   (a, b) = ( x,  y)        C2: x ≤ 0, y ≥ 1   (a, b) = ( y, −x)
    C3: x ≤ −1, y ≤ 0  (a, b) = (−x, −y)        C4: x ≥ 0, y ≤ −1  (a, b) = (−y,  x)
    dd_up, dd_down   dd n (n + a) = a²,  a ≤ n ⇒ dd n (n − a) = a²
    class_count      a class with mutually inverse maps to the quarter plane has exactly Q(n) solutions
    split4           [sol] = Σ_k [sol ∧ C_k]  (n > 0)
    r2_eq_4q         0 < n ⇒ R2 n = 4·Q n
    jacobi_r2        0 < n ⇒ r₂(n) = 4 Σ_{d ∣ n} χ₋₄(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussBox
import lib.TwoSqJacobi

namespace LibR2Quad
open LibMod LibSumScale LibTwoSqCount LibCountBij LibTwoSqP2 LibTwoSqPi LibGaussBox

theorem dd_up (n a : Nat) : dd n (n + a) = a * a := by
  unfold dd; rw [sub_left, sub_zero_le]; lib_nat

theorem sub_of_add (c a : Nat) : c + a - a = c := by rw [show c + a = a + c by lib_nat, sub_left]

theorem dd_down {n a : Nat} (h : a ≤ n) : dd n (n - a) = a * a := by
  obtain ⟨c, hc⟩ := LibHeckeRel.ex_add h
  subst hc
  unfold dd; rw [sub_of_add, sub_zero_le, sub_left]; lib_nat

theorem le_of_sum {a b n : Nat} (h : a * a + b * b = n) : a ≤ n := Nat.le_trans (le_sq a) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
theorem le_of_sum' {a b n : Nat} (h : a * a + b * b = n) : b ≤ n := Nat.le_trans (le_sq b) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))

def sol (n i : Nat) : Bool := Nat.beq (dd n (dv (n + n + 1) i) + dd n (md (n + n + 1) i)) n

theorem class_count (n : Nat) (C : Nat → Nat → Bool) (f g : Nat → Nat → Nat × Nat)
    (hf : ∀ a b, 1 ≤ a → a * a + b * b = n → (f a b).1 < n + n + 1 ∧ (f a b).2 < n + n + 1 ∧ C (f a b).1 (f a b).2 = true
      ∧ dd n (f a b).1 + dd n (f a b).2 = n ∧ g (f a b).1 (f a b).2 = (a, b))
    (hg : ∀ X Y, X < n + n + 1 → Y < n + n + 1 → C X Y = true → dd n X + dd n Y = n →
      1 ≤ (g X Y).1 ∧ (g X Y).1 * (g X Y).1 + (g X Y).2 * (g X Y).2 = n ∧ f (g X Y).1 (g X Y).2 = (X, Y)) :
    S1 (fun i => cond (sol n i && C (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0) ((n + n + 1) * (n + n + 1)) = Q n := by
  rw [LibTwoSqPiQ.Q_P]
  symm
  refine count_bij _ _ (P n (n + 1)) (fun i => sol n i && C (dv (n + n + 1) i) (md (n + n + 1) i))
    (fun i => (n + n + 1) * (f (dv (n + 1) i) (md (n + 1) i)).1 + (f (dv (n + 1) i) (md (n + 1) i)).2)
    (fun j => (n + 1) * (g (dv (n + n + 1) j) (md (n + n + 1) j)).1 + (g (dv (n + n + 1) j) (md (n + n + 1) j)).2)
    (fun i _ hq => ?_) (fun j hj hq => ?_) (fun j hj hq => ?_) (fun i _ hq => ?_)
  · obtain ⟨ha, hab⟩ := P_true hq
    obtain ⟨h1, h2, hC, hd, _⟩ := hf _ _ ha hab
    refine ⟨enc_lt h1 h2, ?_⟩
    show (Nat.beq (dd n (dv (n + n + 1) _) + dd n (md (n + n + 1) _)) n && C (dv (n + n + 1) _) (md (n + n + 1) _)) = true
    rw [(dec h2).1, (dec h2).2, hd, LibMod.beq_self, hC]; rfl
  · obtain ⟨hs, hC⟩ := LibTwoSqPiQ.and_split hq
    have hX := md_lt (n := n + n + 1) (Nat.zero_lt_succ _) j
    have hY : dv (n + n + 1) j < n + n + 1 := by
      cases Nat.lt_or_ge (dv (n + n + 1) j) (n + n + 1) with
      | inl h => exact h
      | inr h => exact absurd (Nat.lt_of_lt_of_le hj (by rw [spec (n + n + 1) j]; exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _))) (Nat.lt_irrefl _)
    obtain ⟨ha, hab, _⟩ := hg _ _ hY hX hC (Nat.eq_of_beq_eq_true hs)
    have hB := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab))
    have hA := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hab))
    exact ⟨enc_lt hA hB, P_mk ha hab hB⟩
  · obtain ⟨hs, hC⟩ := LibTwoSqPiQ.and_split hq
    have hX := md_lt (n := n + n + 1) (Nat.zero_lt_succ _) j
    have hY : dv (n + n + 1) j < n + n + 1 := by
      cases Nat.lt_or_ge (dv (n + n + 1) j) (n + n + 1) with
      | inl h => exact h
      | inr h => exact absurd (Nat.lt_of_lt_of_le hj (by rw [spec (n + n + 1) j]; exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _))) (Nat.lt_irrefl _)
    obtain ⟨_, hab, hfg⟩ := hg _ _ hY hX hC (Nat.eq_of_beq_eq_true hs)
    have hB := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab))
    show (n + n + 1) * (f (dv (n + 1) _) (md (n + 1) _)).1 + (f (dv (n + 1) _) (md (n + 1) _)).2 = j
    rw [(dec hB).1, (dec hB).2, hfg]
    exact (spec (n + n + 1) j).symm
  · obtain ⟨ha, hab⟩ := P_true hq
    obtain ⟨_, h2, _, _, hgf⟩ := hf _ _ ha hab
    show (n + 1) * (g (dv (n + n + 1) _) (md (n + n + 1) _)).1 + (g (dv (n + n + 1) _) (md (n + n + 1) _)).2 = i
    rw [(dec h2).1, (dec h2).2, hgf]
    exact (spec (n + 1) i).symm

theorem sub_sub_self {b n : Nat} (h : b ≤ n) : n - (n - b) = b := by
  obtain ⟨c, hc⟩ := LibHeckeRel.ex_add h
  subst hc; rw [sub_of_add, sub_left]

theorem up_of_lt {n X : Nat} (h : n < X) : ∃ a, 1 ≤ a ∧ X = n + a := by
  obtain ⟨s, hs⟩ := LibHeckeRel.ex_add (Nat.le_of_lt h)
  cases s with
  | zero => rw [hs, Nat.zero_add] at h; exact absurd h (Nat.lt_irrefl n)
  | succ s' => exact ⟨s' + 1, Nat.succ_le_succ (Nat.zero_le s'), by rw [hs]; lib_nat⟩

theorem up_of_le {n X : Nat} (h : n ≤ X) : ∃ a, X = n + a := by
  obtain ⟨s, hs⟩ := LibHeckeRel.ex_add h
  exact ⟨s, by rw [hs]; lib_nat⟩

theorem down_of_le {n X : Nat} (h : X ≤ n) : ∃ c, c ≤ n ∧ X = n - c ∧ n - X = c := by
  obtain ⟨c, hc⟩ := LibHeckeRel.ex_add h
  subst hc
  exact ⟨c, Nat.le_add_right c X, (sub_left c X).symm, sub_of_add c X⟩

theorem down_of_lt {n X : Nat} (h : X < n) : ∃ c, 1 ≤ c ∧ c ≤ n ∧ X = n - c ∧ n - X = c := by
  obtain ⟨c, hc, h1, h2⟩ := down_of_le (Nat.le_of_lt h)
  cases c with
  | zero => rw [h1] at h; exact absurd h (Nat.lt_irrefl _)
  | succ c' => exact ⟨c' + 1, Nat.succ_le_succ (Nat.zero_le c'), hc, h1, h2⟩

theorem lt_box_up {n a : Nat} (h : a ≤ n) : n + a < n + n + 1 := Nat.lt_succ_of_le (Nat.add_le_add_left h n)
theorem lt_box_down (n a : Nat) : n - a < n + n + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le n a) (Nat.le_add_right n n))

theorem sub_lt_n {n a : Nat} (ha : 1 ≤ a) (h : a ≤ n) : n - a < n := by
  obtain ⟨c, hc⟩ := LibHeckeRel.ex_add h
  subst hc; rw [sub_of_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.add_le_add_left ha c)

theorem blt_le {x y : Nat} (h : Nat.blt x y = true) : x < y := Nat.le_of_ble_eq_true h
theorem ble_le {x y : Nat} (h : Nat.ble x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

def C1 (n X Y : Nat) : Bool := Nat.blt n X && Nat.ble n Y
def C2 (n X Y : Nat) : Bool := Nat.ble X n && Nat.blt n Y
def C3 (n X Y : Nat) : Bool := Nat.blt X n && Nat.ble Y n
def C4 (n X Y : Nat) : Bool := Nat.ble n X && Nat.blt Y n

theorem count1 (n : Nat) :
    S1 (fun i => cond (sol n i && C1 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0) ((n + n + 1) * (n + n + 1)) = Q n :=
  class_count n (C1 n) (fun a b => (n + a, n + b)) (fun X Y => (X - n, Y - n))
    (fun a b ha hab => ⟨lt_box_up (le_of_sum hab), lt_box_up (le_of_sum' hab),
      by unfold C1; rw [blt_true (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.add_le_add_left ha n)), ble_true (Nat.le_add_right n b)]; rfl,
      by show dd n (n + a) + dd n (n + b) = n; rw [dd_up, dd_up, hab],
      by show (n + a - n, n + b - n) = (a, b); rw [sub_left, sub_left]⟩)
    (fun X Y _ _ hC hd => by
      unfold C1 at hC
      obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hC
      obtain ⟨a, ha, hX⟩ := up_of_lt (blt_le h1)
      obtain ⟨b, hY⟩ := up_of_le (ble_le h2)
      subst hX; subst hY
      rw [dd_up, dd_up] at hd
      show 1 ≤ n + a - n ∧ (n + a - n) * (n + a - n) + (n + b - n) * (n + b - n) = n ∧ (n + (n + a - n), n + (n + b - n)) = (n + a, n + b)
      rw [sub_left, sub_left]
      exact ⟨ha, hd, rfl⟩)

theorem count2 (n : Nat) :
    S1 (fun i => cond (sol n i && C2 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0) ((n + n + 1) * (n + n + 1)) = Q n :=
  class_count n (C2 n) (fun a b => (n - b, n + a)) (fun X Y => (Y - n, n - X))
    (fun a b ha hab => ⟨lt_box_down n b, lt_box_up (le_of_sum hab),
      by unfold C2; rw [ble_true (Nat.sub_le n b), blt_true (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.add_le_add_left ha n))]; rfl,
      by show dd n (n - b) + dd n (n + a) = n; rw [dd_down (le_of_sum' hab), dd_up, ← hab]; lib_nat,
      by show (n + a - n, n - (n - b)) = (a, b); rw [sub_left, sub_sub_self (le_of_sum' hab)]⟩)
    (fun X Y _ _ hC hd => by
      unfold C2 at hC
      obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hC
      obtain ⟨c, hc, hX, hX'⟩ := down_of_le (ble_le h1)
      obtain ⟨a, ha, hY⟩ := up_of_lt (blt_le h2)
      subst hY
      rw [hX, dd_down hc, dd_up] at hd
      show 1 ≤ n + a - n ∧ (n + a - n) * (n + a - n) + (n - X) * (n - X) = n ∧ (n - (n - X), n + (n + a - n)) = (X, n + a)
      rw [sub_left, hX', ← hX]
      exact ⟨ha, by rw [← hd]; lib_nat, rfl⟩)

theorem count3 (n : Nat) :
    S1 (fun i => cond (sol n i && C3 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0) ((n + n + 1) * (n + n + 1)) = Q n :=
  class_count n (C3 n) (fun a b => (n - a, n - b)) (fun X Y => (n - X, n - Y))
    (fun a b ha hab => ⟨lt_box_down n a, lt_box_down n b,
      by unfold C3; rw [blt_true (sub_lt_n ha (le_of_sum hab)), ble_true (Nat.sub_le n b)]; rfl,
      by show dd n (n - a) + dd n (n - b) = n; rw [dd_down (le_of_sum hab), dd_down (le_of_sum' hab), hab],
      by show (n - (n - a), n - (n - b)) = (a, b); rw [sub_sub_self (le_of_sum hab), sub_sub_self (le_of_sum' hab)]⟩)
    (fun X Y _ _ hC hd => by
      unfold C3 at hC
      obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hC
      obtain ⟨a, ha, han, hX, hX'⟩ := down_of_lt (blt_le h1)
      obtain ⟨b, hbn, hY, hY'⟩ := down_of_le (ble_le h2)
      rw [hX, hY, dd_down han, dd_down hbn] at hd
      show 1 ≤ n - X ∧ (n - X) * (n - X) + (n - Y) * (n - Y) = n ∧ (n - (n - X), n - (n - Y)) = (X, Y)
      rw [hX', hY', ← hX, ← hY]
      exact ⟨ha, hd, rfl⟩)

theorem count4 (n : Nat) :
    S1 (fun i => cond (sol n i && C4 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0) ((n + n + 1) * (n + n + 1)) = Q n :=
  class_count n (C4 n) (fun a b => (n + b, n - a)) (fun X Y => (n - Y, X - n))
    (fun a b ha hab => ⟨lt_box_up (le_of_sum' hab), lt_box_down n a,
      by unfold C4; rw [ble_true (Nat.le_add_right n b), blt_true (sub_lt_n ha (le_of_sum hab))]; rfl,
      by show dd n (n + b) + dd n (n - a) = n; rw [dd_up, dd_down (le_of_sum hab), ← hab]; lib_nat,
      by show (n - (n - a), n + b - n) = (a, b); rw [sub_sub_self (le_of_sum hab), sub_left]⟩)
    (fun X Y _ _ hC hd => by
      unfold C4 at hC
      obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hC
      obtain ⟨b, hX⟩ := up_of_le (ble_le h1)
      obtain ⟨a, ha, han, hY, hY'⟩ := down_of_lt (blt_le h2)
      subst hX
      rw [hY, dd_up, dd_down han] at hd
      show 1 ≤ n - Y ∧ (n - Y) * (n - Y) + (n + b - n) * (n + b - n) = n ∧ (n + (n + b - n), n - (n - Y)) = (n + b, Y)
      rw [sub_left, hY', ← hY]
      exact ⟨ha, by rw [← hd]; lib_nat, rfl⟩)

theorem vals_lt {n X : Nat} (h : X < n) :
    Nat.blt n X = false ∧ Nat.ble X n = true ∧ Nat.blt X n = true ∧ Nat.ble n X = false :=
  ⟨blt_false (Nat.le_of_lt h), ble_true (Nat.le_of_lt h), blt_true h, ble_false h⟩

theorem vals_gt {n X : Nat} (h : n < X) :
    Nat.blt n X = true ∧ Nat.ble X n = false ∧ Nat.blt X n = false ∧ Nat.ble n X = true :=
  ⟨blt_true h, ble_false h, blt_false (Nat.le_of_lt h), ble_true (Nat.le_of_lt h)⟩

theorem vals_eq (n : Nat) :
    Nat.blt n n = false ∧ Nat.ble n n = true ∧ Nat.blt n n = false ∧ Nat.ble n n = true :=
  ⟨blt_false (Nat.le_refl n), ble_true (Nat.le_refl n), blt_false (Nat.le_refl n), ble_true (Nat.le_refl n)⟩

theorem trich (X n : Nat) : X < n ∨ X = n ∨ n < X := by
  cases Nat.lt_or_ge X n with
  | inl h => exact Or.inl h
  | inr h =>
    cases Nat.lt_or_ge n X with
    | inl h' => exact Or.inr (Or.inr h')
    | inr h' => exact Or.inr (Or.inl (Nat.le_antisymm h' h))

theorem dd_self (m : Nat) : dd m m = 0 := dd_up m 0

theorem split4 {n : Nat} (hn : 0 < n) (X Y : Nat) (s : Bool) (hs : s = true → dd n X + dd n Y = n) :
    cond s 1 0 = cond (s && C1 n X Y) 1 0 + cond (s && C2 n X Y) 1 0 + cond (s && C3 n X Y) 1 0 + cond (s && C4 n X Y) 1 0 := by
  unfold C1 C2 C3 C4
  rcases trich X n with hX | hX | hX <;> rcases trich Y n with hY | hY | hY
  · obtain ⟨a1, a2, a3, a4⟩ := vals_lt hX; obtain ⟨b1, b2, b3, b4⟩ := vals_lt hY
    rw [a1, a2, a3, a4, b1, b2, b3, b4]; cases s <;> rfl
  · obtain ⟨a1, a2, a3, a4⟩ := vals_lt hX; subst hY; obtain ⟨b1, b2, _, _⟩ := vals_eq Y
    rw [a1, a2, a3, a4, b1, b2]; cases s <;> rfl
  · obtain ⟨a1, a2, a3, a4⟩ := vals_lt hX; obtain ⟨b1, b2, b3, b4⟩ := vals_gt hY
    rw [a1, a2, a3, a4, b1, b2, b3, b4]; cases s <;> rfl
  · subst hX; obtain ⟨b1, b2, b3, b4⟩ := vals_lt hY; obtain ⟨a1, a2, _, _⟩ := vals_eq X
    rw [a1, a2, b1, b2, b3, b4]; cases s <;> rfl
  · subst hX; subst hY
    cases s
    · rfl
    · exfalso
      have h := hs rfl
      rw [dd_self] at h
      rw [← h] at hn; exact Nat.lt_irrefl 0 hn
  · subst hX; obtain ⟨b1, b2, b3, b4⟩ := vals_gt hY; obtain ⟨a1, a2, _, _⟩ := vals_eq X
    rw [a1, a2, b1, b2, b3, b4]; cases s <;> rfl
  · obtain ⟨a1, a2, a3, a4⟩ := vals_gt hX; obtain ⟨b1, b2, b3, b4⟩ := vals_lt hY
    rw [a1, a2, a3, a4, b1, b2, b3, b4]; cases s <;> rfl
  · obtain ⟨a1, a2, a3, a4⟩ := vals_gt hX; subst hY; obtain ⟨b1, b2, _, _⟩ := vals_eq Y
    rw [a1, a2, a3, a4, b1, b2]; cases s <;> rfl
  · obtain ⟨a1, a2, a3, a4⟩ := vals_gt hX; obtain ⟨b1, b2, b3, b4⟩ := vals_gt hY
    rw [a1, a2, a3, a4, b1, b2, b3, b4]; cases s <;> rfl

theorem r2_eq_4q {n : Nat} (hn : 0 < n) : R2 n = 4 * Q n := by
  unfold R2
  rw [S1_pair (n + n + 1) (Nat.zero_lt_succ _) (fun X Y => cond (Nat.beq (dd n X + dd n Y) n) 1 0) (n + n + 1)]
  show S1 (fun i => cond (sol n i) 1 0) ((n + n + 1) * (n + n + 1)) = 4 * Q n
  rw [S1_ext _ (fun i => cond (sol n i && C1 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0
      + cond (sol n i && C2 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0
      + cond (sol n i && C3 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0
      + cond (sol n i && C4 n (dv (n + n + 1) i) (md (n + n + 1) i)) 1 0) _
    (fun i _ => split4 hn _ _ (sol n i) (fun h => Nat.eq_of_beq_eq_true h))]
  rw [S1_add2, S1_add2, S1_add2, count1, count2, count3, count4]
  lib_nat

/-- **Jacobi's two-square theorem**: r₂(n) = 4 Σ_{d ∣ n} χ₋₄(d) for n > 0. -/
theorem jacobi_r2 {n : Nat} (hn : 0 < n) :
    (R2 n : Int) = 4 * LibEisGen.e LibInt.intR (LibChi4.chi4 LibInt.intR) (LibDivFun.one1 LibInt.intR) n := by
  rw [r2_eq_4q hn, ← LibTwoSqJacobi.jacobi_Q hn]
  show ((4 * Q n : Nat) : Int) = 4 * (Q n : Int)
  rfl

end LibR2Quad

#print axioms LibR2Quad.dd_up
#print axioms LibR2Quad.dd_down
#print axioms LibR2Quad.class_count
#print axioms LibR2Quad.sub_sub_self
#print axioms LibR2Quad.up_of_lt
#print axioms LibR2Quad.up_of_le
#print axioms LibR2Quad.down_of_le
#print axioms LibR2Quad.down_of_lt
#print axioms LibR2Quad.lt_box_up
#print axioms LibR2Quad.lt_box_down
#print axioms LibR2Quad.sub_lt_n
#print axioms LibR2Quad.count1
#print axioms LibR2Quad.count2
#print axioms LibR2Quad.count3
#print axioms LibR2Quad.count4
#print axioms LibR2Quad.vals_lt
#print axioms LibR2Quad.vals_gt
#print axioms LibR2Quad.vals_eq
#print axioms LibR2Quad.trich
#print axioms LibR2Quad.dd_self
#print axioms LibR2Quad.split4
#print axioms LibR2Quad.r2_eq_4q
#print axioms LibR2Quad.jacobi_r2

#print axioms LibR2Quad.sub_of_add
#print axioms LibR2Quad.le_of_sum
#print axioms LibR2Quad.le_of_sum'
#print axioms LibR2Quad.blt_le
#print axioms LibR2Quad.ble_le
