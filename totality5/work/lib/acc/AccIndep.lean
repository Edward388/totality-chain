import lib.acc.AccZsMerge
import lib.acc.AccHashCnt
/-
  lib/acc/AccIndep.lean — T46 shared library, P vs NP cell 5' (round 406, wall W60/depth 3: a greedy independent
  set). For a conflict relation c (c j' j: the earlier j' conflicts with j), the greedy set X takes j when no earlier
  member conflicts with it (X_eq; built from the prefix sets gr m, gr_stable). Members never conflict (indep), every
  non-member has an earlier conflicting member (cover), and if every j' has at most D later conflicts below n then
  n ≤ (D + 1) |X| (greedy_size, by charging each non-member to a member and swapping the double sum).
    gr_stable, anyN_congr, X_eq, indep, cover, gsum_pos, one_le, gsum_le', cnt_gsum, sumD, greedy_size
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccIndep
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccZsWin (anyN anyN_true anyN_false)
open LibAccZsMerge (gsum_cond)

/-- the greedy set among the first m indices. -/
def gr (c : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | m + 1 => fun j => cond (Nat.beq j m) (!(anyN (fun j' => gr c m j' && c j' m) m)) (gr c m j)

/-- the greedy set. -/
def GX (c : Nat → Nat → Bool) (j : Nat) : Bool := gr c (j + 1) j

theorem gr_stable (c : Nat → Nat → Bool) : ∀ m j, j < m → gr c m j = GX c j
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | m + 1, j, h => by
    show cond (Nat.beq j m) (!(anyN (fun j' => gr c m j' && c j' m) m)) (gr c m j) = GX c j
    match Nat.lt_or_ge j m with
    | .inl l =>
      rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt l)]
      exact gr_stable c m j l
    | .inr g =>
      have e : j = m := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      subst e
      rfl

theorem anyN_congr (f g : Nat → Bool) : ∀ m, (∀ j, j < m → f j = g j) → anyN f m = anyN g m
  | 0, _ => rfl
  | m + 1, h => by
    show (anyN f m || f m) = (anyN g m || g m)
    rw [anyN_congr f g m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem X_eq (c : Nat → Nat → Bool) (j : Nat) : GX c j = !(anyN (fun j' => GX c j' && c j' j) j) := by
  show cond (Nat.beq j j) (!(anyN (fun j' => gr c j j' && c j' j) j)) (gr c j j) = _
  rw [LibMod.beq_self]
  show (!(anyN (fun j' => gr c j j' && c j' j) j)) = _
  rw [anyN_congr _ (fun j' => GX c j' && c j' j) j (fun j' hj' => by rw [gr_stable c j j' hj'])]

/-- **Members never conflict.** -/
theorem indep (c : Nat → Nat → Bool) (j' j : Nat) (hj' : GX c j' = true) (hj : GX c j = true) (hlt : j' < j) :
    c j' j = false := by
  cases hc : c j' j with
  | false => rfl
  | true =>
    have e := X_eq c j
    rw [hj] at e
    cases ha : anyN (fun j' => GX c j' && c j' j) j with
    | false =>
      have z := anyN_false _ j ha j' hlt
      rw [hj', hc] at z
      exact absurd z (fun w => Bool.noConfusion w)
    | true => rw [ha] at e; exact absurd e (fun w => Bool.noConfusion w)

/-- **Every non-member has an earlier conflicting member.** -/
theorem cover (c : Nat → Nat → Bool) (j : Nat) (h : GX c j = false) :
    ∃ j', j' < j ∧ (GX c j' && c j' j) = true := by
  have e := X_eq c j
  rw [h] at e
  cases ha : anyN (fun j' => GX c j' && c j' j) j with
  | true => exact anyN_true _ j ha
  | false => rw [ha] at e; exact absurd e (fun w => Bool.noConfusion w)

theorem gsum_pos (f : Nat → Nat) (j0 : Nat) : ∀ n, j0 < n → f j0 ≤ gsum f n
  | 0, h => absurd h (Nat.not_lt_zero j0)
  | n + 1, h => by
    show f j0 ≤ gsum f n + f n
    match Nat.lt_or_ge j0 n with
    | .inl l => exact Nat.le_trans (gsum_pos f j0 n l) (Nat.le_add_right _ _)
    | .inr g =>
      have e : j0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [e]; exact Nat.le_add_left _ _

/-- each index is a member or is charged to a member. -/
theorem one_le (c : Nat → Nat → Bool) (n j : Nat) (hj : j < n) :
    1 ≤ cond (GX c j) 1 0 + gsum (fun j' => cond (GX c j' && c j' j) 1 0) n := by
  cases hx : GX c j with
  | true => exact Nat.le_add_right 1 _
  | false =>
    match cover c j hx with
    | ⟨j', hlt, hb⟩ =>
      have := gsum_pos (fun j' => cond (GX c j' && c j' j) 1 0) j' n (Nat.lt_trans hlt hj)
      show 1 ≤ 0 + _
      rw [Nat.zero_add]
      refine Nat.le_trans ?_ this
      show 1 ≤ cond (GX c j' && c j' j) 1 0
      rw [hb]; exact Nat.le_refl 1

theorem gsum_le' (f g : Nat → Nat) : ∀ N, (∀ i, i < N → f i ≤ g i) → gsum f N ≤ gsum g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => Nat.add_le_add (gsum_le' f g N (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h N (Nat.lt_succ_self N))

theorem cnt_gsum (P : Nat → Bool) : ∀ n, cntS P n = gsum (fun j => cond (P j) 1 0) n
  | 0 => rfl
  | n + 1 => by
    show cntS P n + cond (P n) 1 0 = gsum (fun j => cond (P j) 1 0) n + cond (P n) 1 0
    rw [cnt_gsum P n]

theorem sumD (P : Nat → Bool) (D : Nat) : ∀ N, gsum (fun j => cond (P j) D 0) N = gsum (fun j => cond (P j) 1 0) N * D
  | 0 => by show 0 = 0 * D; rw [Nat.zero_mul]
  | N + 1 => by
    show gsum (fun j => cond (P j) D 0) N + cond (P N) D 0 = (gsum (fun j => cond (P j) 1 0) N + cond (P N) 1 0) * D
    rw [sumD P D N]
    cases P N with
    | false => rfl
    | true => exact (Nat.succ_mul _ D).symm

/-- **Greedy independent set size:** n ≤ (D + 1) |X|. -/
theorem greedy_size (c : Nat → Nat → Bool) (n D : Nat)
    (hD : ∀ j', j' < n → gsum (fun j => cond (c j' j) 1 0) n ≤ D) : n ≤ (D + 1) * cntS (GX c) n := by
  have h1 : gsum (fun _ => 1) n ≤ gsum (fun j => cond (GX c j) 1 0 + gsum (fun j' => cond (GX c j' && c j' j) 1 0) n) n :=
    gsum_le' _ _ n (fun j hj => one_le c n j hj)
  rw [gsum_add, gsum_swap (fun j j' => cond (GX c j' && c j' j) 1 0) n n, LibAccHashCnt.gsum_const 1 n,
    Nat.mul_one, ← cnt_gsum] at h1
  have h2 : gsum (fun j' => gsum (fun j => cond (GX c j' && c j' j) 1 0) n) n ≤ gsum (fun j' => cond (GX c j') D 0) n :=
    gsum_le' _ _ n (fun j' hj' => by
      cases hx : GX c j' with
      | false => exact Nat.le_of_eq (LibAccZsBlk.gsum_zero' _ n (fun _ _ => rfl))
      | true => exact hD j' hj')
  have h3 : gsum (fun j' => cond (GX c j') D 0) n = cntS (GX c) n * D := by
    rw [cnt_gsum]; exact sumD (GX c) D n
  rw [h3] at h2
  have := Nat.le_trans h1 (Nat.add_le_add_left h2 _)
  rw [Nat.succ_mul, Nat.add_comm]
  exact Nat.le_trans this (Nat.le_of_eq (by rw [Nat.mul_comm]))

end LibAccIndep

#print axioms LibAccIndep.gr_stable
#print axioms LibAccIndep.anyN_congr
#print axioms LibAccIndep.X_eq
#print axioms LibAccIndep.indep
#print axioms LibAccIndep.cover
#print axioms LibAccIndep.gsum_pos
#print axioms LibAccIndep.one_le
#print axioms LibAccIndep.gsum_le'
#print axioms LibAccIndep.cnt_gsum
#print axioms LibAccIndep.sumD
#print axioms LibAccIndep.greedy_size
