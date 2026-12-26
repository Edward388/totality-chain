import lib.acc.AccDep2Hard
import lib.acc.AccDep2Gen
/-
  lib/acc/AccAORep.lean — T46 shared library, P vs NP cell 5' (round 383, wall W60: gates as single-input functions).
  gen_sep_g: AccDep2Gen.gen_sep for any Hard6 target. single_rep: a gate value V on mixed inputs (free set P, base
  point) that depends, among free positions, only on positions of a predicate D with at most one free D-position,
  is cond (y t) u v on the free cube (t found by search, lnz). md6_congr: a MOD_6 form is unchanged mod 6 by flips at
  positions of weight 0 mod 6.
    gen_sep_g, md6_congr, dep_free, single_rep
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccAORep
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF cnt_lt gval Sep)
open LibAccDep2Sub (lnz lnz_lt lnz_spec sel_mem)
open LibAccDep2Hard (Hard6 dep2_sep_g)
open LibAccDep2Gen (mixF gval_unit)
open LibAccFormCeil (unit)

/-- **Abstract depth-2 separation, general target.** -/
theorem gen_sep_g (k r : Nat) (S : Nat → Bool) (A hS : Nat → Nat → Nat) (J u v : Nat → Nat)
    (G : Nat → (Nat → Bool) → Nat) (T : Nat → Bool) (g : (Nat → Bool) → Bool)
    (hG : ∀ i, i < r → ∀ y, G i y = cond (S i) (hS i (md 6 (sw (A i) y k))) (cond (y (J i)) (u i) (v i)))
    (hJ : ∀ i, i < r → S i = false → J i < k) (hard : Hard6 g k (cntS S r + 1))
    (hc : ∀ y, T (md 6 (gsum (fun i => G i y) r)) = g y) : False := by
  let a : Nat → Nat → Nat := fun i => cond (S i) (A i) (unit (J i))
  let h : Nat → Nat → Nat := fun i => cond (S i) (hS i) (fun z => cond (Nat.beq z 0) (v i) (u i))
  apply dep2_sep_g S k a h J r T g _ hard
  · intro y
    have e : gsum (gval k a h y) r = gsum (fun i => G i y) r := by
      apply gsum_congr
      intro i hi
      rw [hG i hi y]
      show h i (md 6 (sw (a i) y k)) = _
      cases hs : S i
      · show cond (S i) (hS i) (fun z => cond (Nat.beq z 0) (v i) (u i)) (md 6 (sw (cond (S i) (A i) (unit (J i))) y k)) = _
        rw [hs]
        exact gval_unit k y (J i) (u i) (v i) (hJ i hi hs)
      · show cond (S i) (hS i) (fun z => cond (Nat.beq z 0) (v i) (u i)) (md 6 (sw (cond (S i) (A i) (unit (J i))) y k)) = _
        rw [hs]; rfl
    rw [e]
    exact hc y
  · intro i hi hs
    refine ⟨hJ i hi hs, ?_⟩
    intro t _ hne
    show md 6 (cond (S i) (A i) (unit (J i)) t) = 0
    rw [hs]
    show md 6 (cond (Nat.beq t (J i)) 1 0) = 0
    rw [LibAccMod2Affine.beq_ne hne]
    rfl

/-- flips at weight-0 (mod 6) positions do not change a form mod 6. -/
theorem md6_congr (a : Nat → Nat) (x y : Nat → Bool) : ∀ n, (∀ j, j < n → x j ≠ y j → md 6 (a j) = 0) →
    md 6 (sw a x n) = md 6 (sw a y n)
  | 0, _ => rfl
  | n + 1, h => by
    show md 6 (sw a x n + cond (x n) (a n) 0) = md 6 (sw a y n + cond (y n) (a n) 0)
    rw [md_add (by decide : 0 < 6), md_add (by decide : 0 < 6) (sw a y n),
      md6_congr a x y n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    cases hx : x n <;> cases hy : y n
    · rfl
    · show md 6 (md 6 (sw a y n) + md 6 0) = md 6 (md 6 (sw a y n) + md 6 (a n))
      rw [h n (Nat.lt_succ_self n) (by rw [hx, hy]; exact fun w => Bool.noConfusion w)]
      rfl
    · show md 6 (md 6 (sw a y n) + md 6 (a n)) = md 6 (md 6 (sw a y n) + md 6 0)
      rw [h n (Nat.lt_succ_self n) (by rw [hx, hy]; exact fun w => Bool.noConfusion w)]
      rfl
    · rfl

/-- mixed inputs agreeing at the free cube index of J agree at every free D-position when J is the only one. -/
theorem dep_free (P base : Nat → Bool) (D : Nat → Bool) (n : Nat)
    (hu : ∀ j j', j < n → j' < n → P j = true → P j' = true → D j = true → D j' = true → j = j')
    (y y' : Nat → Bool) (hy : y (cntS P (lnz P (fun j => cond (D j) 1 0) n)) = y' (cntS P (lnz P (fun j => cond (D j) 1 0) n))) :
    ∀ j, j < n → D j = true → mixF P base y j = mixF P base y' j := by
  intro j hj hd
  show cond (P j) (y (cntS P j)) (base j) = cond (P j) (y' (cntS P j)) (base j)
  cases hp : P j
  · rfl
  · have spec := lnz_spec P (fun j => cond (D j) 1 0) n (fun u w hu1 hw1 pu pw nu nw => by
      have du : D u = true := by
        cases q : D u
        · have nu' : Nat.beq (md 6 (cond (D u) 1 0)) 0 = false := nu
          rw [q] at nu'; exact absurd nu' (fun w => Bool.noConfusion w)
        · rfl
      have dw : D w = true := by
        cases q : D w
        · have nw' : Nat.beq (md 6 (cond (D w) 1 0)) 0 = false := nw
          rw [q] at nw'; exact absurd nw' (fun w => Bool.noConfusion w)
        · rfl
      exact hu u w hu1 hw1 pu pw du dw)
    match Nat.decEq j (lnz P (fun j => cond (D j) 1 0) n) with
    | isTrue e => rw [e]; exact hy
    | isFalse ne =>
      have z := spec j hj hp ne
      have z' : md 6 (cond (D j) 1 0) = 0 := z
      rw [hd] at z'
      exact absurd z' (by decide)

/-- **Single-input representation on the free cube.** -/
theorem single_rep (P base : Nat → Bool) (D : Nat → Bool) (n : Nat) (V : (Nat → Bool) → Nat)
    (hu : ∀ j j', j < n → j' < n → P j = true → P j' = true → D j = true → D j' = true → j = j')
    (hV : ∀ x x', (∀ j, j < n → D j = true → x j = x' j) → V x = V x') (kpos : 0 < cntS P n) :
    ∃ t, t < cntS P n ∧ ∃ u v, ∀ y, V (mixF P base y) = cond (y t) u v := by
  have npos : 0 < n := by
    cases n with
    | zero => exact absurd kpos (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  let J := lnz P (fun j => cond (D j) 1 0) n
  cases hq : P J
  · refine ⟨0, kpos, V (mixF P base (fun _ => false)), V (mixF P base (fun _ => false)), ?_⟩
    intro y
    have spec := lnz_spec P (fun j => cond (D j) 1 0) n (fun u w hu1 hw1 pu pw nu nw => by
      have du : D u = true := by
        cases q : D u
        · have nu' : Nat.beq (md 6 (cond (D u) 1 0)) 0 = false := nu
          rw [q] at nu'; exact absurd nu' (fun w => Bool.noConfusion w)
        · rfl
      have dw : D w = true := by
        cases q : D w
        · have nw' : Nat.beq (md 6 (cond (D w) 1 0)) 0 = false := nw
          rw [q] at nw'; exact absurd nw' (fun w => Bool.noConfusion w)
        · rfl
      exact hu u w hu1 hw1 pu pw du dw)
    have e : V (mixF P base y) = V (mixF P base (fun _ => false)) := by
      apply hV
      intro j hj hd
      show cond (P j) (y (cntS P j)) (base j) = cond (P j) false (base j)
      cases hp : P j
      · rfl
      · exfalso
        match Nat.decEq j J with
        | isTrue ej => rw [ej] at hp; rw [hq] at hp; exact Bool.noConfusion hp
        | isFalse ne =>
          have z : md 6 (cond (D j) 1 0) = 0 := spec j hj hp ne
          rw [hd] at z
          exact absurd z (by decide)
    rw [e]; cases y 0 <;> rfl
  · refine ⟨cntS P J, cnt_lt P J n hq (lnz_lt P _ n npos), V (mixF P base (fun _ => true)),
      V (mixF P base (fun _ => false)), ?_⟩
    intro y
    cases hy : y (cntS P J)
    · show V (mixF P base y) = V (mixF P base (fun _ => false))
      exact hV _ _ (dep_free P base D n hu y (fun _ => false) hy)
    · show V (mixF P base y) = V (mixF P base (fun _ => true))
      exact hV _ _ (dep_free P base D n hu y (fun _ => true) hy)

end LibAccAORep

#print axioms LibAccAORep.gen_sep_g
#print axioms LibAccAORep.md6_congr
#print axioms LibAccAORep.dep_free
#print axioms LibAccAORep.single_rep
