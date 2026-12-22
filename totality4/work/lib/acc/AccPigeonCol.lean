import lib.acc.AccBlockMake
import lib.acc.AccHashAvg
/-
  lib/acc/AccPigeonCol.lean — T46 shared library, P vs NP cell 5' (round 389, wall W60/depth 3: equal-column class).
  For s forms A 0 … A (s−1), the column code cd A j s (base-6 digits of the column of input j mod 6) is below 6^s
  (cd_lt) and determines the column (cd_inj, via div_unique). Splitting X by code (cls) and taking the code with the
  largest class (amx, a finite argmax) gives a class inside X with |X| ≤ 6^s |class| (big_class) on which every form
  is constant mod 6 (cls_same). No choice: the class is computed.
    cd_lt, cd_inj, sum_cls, amx_ge, amx_lt, sum_le_max, big_class, cls_X, cls_same
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccPigeonCol
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashSum (gsum_add gsum_pt)
open LibAccHashAvg (gsum_le)
open LibAccHashCnt (gsum_const)

/-- base-6 column code of input j for the forms A 0 … A (s−1). -/
def cd (A : Nat → Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => md 6 (A s j) + 6 * cd A j s

theorem cd_lt (A : Nat → Nat → Nat) (j : Nat) : ∀ s, cd A j s < 6 ^ s
  | 0 => Nat.succ_pos 0
  | s + 1 => by
    show md 6 (A s j) + 6 * cd A j s < 6 ^ s * 6
    have hd : md 6 (A s j) < 6 := md_lt (by decide) _
    have hc : cd A j s + 1 ≤ 6 ^ s := cd_lt A j s
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_right hd (6 * cd A j s)) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right 6 hc))
    lib_nat

theorem cd_inj (A : Nat → Nat → Nat) (j j' : Nat) : ∀ s, cd A j s = cd A j' s → ∀ i, i < s → md 6 (A i j) = md 6 (A i j')
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | s + 1, h, i, hi => by
    have h' : 6 * cd A j s + md 6 (A s j) = 6 * cd A j' s + md 6 (A s j') := by
      have h2 : md 6 (A s j) + 6 * cd A j s = md 6 (A s j') + 6 * cd A j' s := h
      rw [Nat.add_comm (6 * cd A j s), Nat.add_comm (6 * cd A j' s)]
      exact h2
    have u := div_unique (n := 6) (cd A j s) (cd A j' s) (md 6 (A s j)) (md 6 (A s j')) (md_lt (by decide) _)
      (md_lt (by decide) _) h'
    match Nat.lt_or_ge i s with
    | .inl l => exact cd_inj A j j' s u.1 i l
    | .inr g =>
      have e : i = s := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [e]; exact u.2

/-- inputs of X with column code c. -/
def cls (A : Nat → Nat → Nat) (s : Nat) (X : Nat → Bool) (c j : Nat) : Bool := X j && Nat.beq (cd A j s) c

theorem sum_cls (A : Nat → Nat → Nat) (s : Nat) (X : Nat → Bool) (N : Nat) (hN : ∀ j, cd A j s < N) :
    ∀ n, gsum (fun c => cntS (cls A s X c) n) N = cntS X n
  | 0 => by
    show gsum (fun _ => 0) N = 0
    rw [gsum_const, Nat.mul_zero]
  | n + 1 => by
    show gsum (fun c => cntS (cls A s X c) n + cond (cls A s X c n) 1 0) N = cntS X n + cond (X n) 1 0
    rw [gsum_add, sum_cls A s X N hN n]
    cases hx : X n
    · show cntS X n + gsum (fun c => cond (X n && Nat.beq (cd A n s) c) 1 0) N = cntS X n + 0
      rw [gsum_congr _ (fun _ => 0) N (fun c _ => by show cond (X n && Nat.beq (cd A n s) c) 1 0 = 0; rw [hx]; rfl),
        gsum_const, Nat.mul_zero]
    · show cntS X n + gsum (fun c => cond (X n && Nat.beq (cd A n s) c) 1 0) N = cntS X n + 1
      rw [gsum_congr _ (fun c => cond (Nat.beq (cd A n s) c) ((fun _ => 1) c) 0) N
        (fun c _ => by show cond (X n && Nat.beq (cd A n s) c) 1 0 = _; rw [hx]; rfl),
        gsum_pt (fun _ => 1) (cd A n s) N (hN n)]

/-- finite argmax. -/
def amx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => cond (Nat.blt (f (amx f N)) (f N)) N (amx f N)

theorem amx_ge (f : Nat → Nat) : ∀ N c, c < N → f c ≤ f (amx f N)
  | 0, c, h => absurd h (Nat.not_lt_zero c)
  | N + 1, c, h => by
    show f c ≤ f (cond (Nat.blt (f (amx f N)) (f N)) N (amx f N))
    have last : c < N ∨ c = N := by
      match Nat.lt_or_ge c N with
      | .inl l => exact .inl l
      | .inr g => exact .inr (Nat.le_antisymm (Nat.le_of_lt_succ h) g)
    match Nat.lt_or_ge (f (amx f N)) (f N) with
    | .inl l =>
      rw [LibAccSignQ.blt_lt l]
      match last with
      | .inl lc => exact Nat.le_trans (amx_ge f N c lc) (Nat.le_of_lt l)
      | .inr ec => rw [ec]; exact Nat.le_refl _
    | .inr g =>
      rw [LibAccBlockMake.blt_false g]
      match last with
      | .inl lc => exact amx_ge f N c lc
      | .inr ec => rw [ec]; exact g

theorem amx_lt (f : Nat → Nat) : ∀ N, 0 < N → amx f N < N
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | N + 1, _ => by
    have ih : 0 < N → amx f N < N := amx_lt f N
    show cond (Nat.blt (f (amx f N)) (f N)) N (amx f N) < N + 1
    cases Nat.blt (f (amx f N)) (f N)
    · cases N with
      | zero => exact Nat.succ_pos 0
      | succ N' => exact Nat.lt_trans (ih (Nat.succ_pos N')) (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self N

theorem sum_le_max (f : Nat → Nat) (N : Nat) : gsum f N ≤ N * f (amx f N) := by
  rw [← gsum_const]
  exact gsum_le f _ N (fun c hc => amx_ge f N c hc)

/-- **Pigeonhole: a computed class with |X| ≤ 6^s |class|.** -/
theorem big_class (A : Nat → Nat → Nat) (s : Nat) (X : Nat → Bool) (n : Nat) :
    cntS X n ≤ 6 ^ s * cntS (cls A s X (amx (fun c => cntS (cls A s X c) n) (6 ^ s))) n := by
  rw [← sum_cls A s X (6 ^ s) (fun j => cd_lt A j s) n]
  exact sum_le_max _ _

theorem cls_X (A : Nat → Nat → Nat) (s : Nat) (X : Nat → Bool) (c j : Nat) (h : cls A s X c j = true) : X j = true := by
  cases hx : X j
  · have w : (X j && Nat.beq (cd A j s) c) = true := h
    rw [hx] at w; exact absurd w (fun z => Bool.noConfusion z)
  · rfl

/-- **Every form is constant mod 6 on a class.** -/
theorem cls_same (A : Nat → Nat → Nat) (s : Nat) (X : Nat → Bool) (c j j' : Nat) (h : cls A s X c j = true)
    (h' : cls A s X c j' = true) : ∀ i, i < s → md 6 (A i j) = md 6 (A i j') := by
  have e1 : cd A j s = c := by
    have w : (X j && Nat.beq (cd A j s) c) = true := h
    cases q : Nat.beq (cd A j s) c
    · rw [q] at w; cases q2 : X j <;> rw [q2] at w <;> exact absurd w (fun z => Bool.noConfusion z)
    · exact Nat.eq_of_beq_eq_true q
  have e2 : cd A j' s = c := by
    have w : (X j' && Nat.beq (cd A j' s) c) = true := h'
    cases q : Nat.beq (cd A j' s) c
    · rw [q] at w; cases q2 : X j' <;> rw [q2] at w <;> exact absurd w (fun z => Bool.noConfusion z)
    · exact Nat.eq_of_beq_eq_true q
  exact cd_inj A j j' s (e1.trans e2.symm)

end LibAccPigeonCol

#print axioms LibAccPigeonCol.cd_lt
#print axioms LibAccPigeonCol.cd_inj
#print axioms LibAccPigeonCol.sum_cls
#print axioms LibAccPigeonCol.amx_ge
#print axioms LibAccPigeonCol.amx_lt
#print axioms LibAccPigeonCol.sum_le_max
#print axioms LibAccPigeonCol.big_class
#print axioms LibAccPigeonCol.cls_X
#print axioms LibAccPigeonCol.cls_same
