import lib.acc.AccAOKill
import lib.acc.AccDep2Wire
/-
  lib/acc/AccAOCount.lean — T46 shared library, P vs NP cell 5' (round 382, wall W60: free inputs after killing).
  After the greedy pass of AccAOKill the free positions below n (not in the fixed list) number at least |X| minus the
  number of bad AND/OR gates (free_ge): positions outside X are fixed by zl (free_zl), and each kill fixes one more
  position (one_less). The final list is zl followed by at most #bad entries (ka_split).
    cnt_congr, one_less, free_app, free_zl, isBadAO, ka_split, free_ge
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccAOCount
open LibMod
open LibAccMod2Affine (beq_ne)
open LibAccSignFix (memK cK)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX)
open LibAccAOKill (LG badL zl stepA KA memK_zl memK_app_r app_assoc)
open LibAccACLin (optApp pickL memK_app)
open LibAccGrowth (len_app2)

theorem cnt_congr (P P' : Nat → Bool) : ∀ n, (∀ j, j < n → P j = P' j) → cntS P n = cntS P' n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS P n + cond (P n) 1 0 = cntS P' n + cond (P' n) 1 0
    rw [cnt_congr P P' n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

/-- removing one position: cntS P n = cntS (P minus p) n + [p < n and P p]. -/
theorem one_less (P : Nat → Bool) (p : Nat) : ∀ n,
    cntS P n = cntS (fun j => P j && !Nat.beq p j) n + cond (Nat.blt p n && P p) 1 0
  | 0 => by show 0 = 0 + cond (false && P p) 1 0; rfl
  | n + 1 => by
    show cntS P n + cond (P n) 1 0
      = cntS (fun j => P j && !Nat.beq p j) n + cond (P n && !Nat.beq p n) 1 0 + cond (Nat.blt p (n + 1) && P p) 1 0
    rw [one_less P p n]
    match Nat.lt_or_ge p n with
    | .inl l =>
      rw [LibAccSignQ.blt_lt l, LibAccSignQ.blt_lt (Nat.lt_trans l (Nat.lt_succ_self n)), beq_ne (Nat.ne_of_lt l)]
      generalize cntS (fun j => P j && !Nat.beq p j) n = A
      cases P n <;> cases P p <;> first | rfl | lib_nat
    | .inr g =>
      match Nat.lt_or_ge p (n + 1) with
      | .inl l2 =>
        have e : p = n := Nat.le_antisymm (Nat.le_of_lt_succ l2) g
        subst e
        have b0 : Nat.blt p p = false := by
          cases q : Nat.blt p p
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_succ_le_self p)
        rw [b0, LibAccSignQ.blt_lt l2, beq_self]
        generalize cntS (fun j => P j && !Nat.beq p j) p = A
        cases P p <;> first | rfl | lib_nat
      | .inr g2 =>
        have b0 : Nat.blt p n = false := by
          cases q : Nat.blt p n
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le g))
        have b1 : Nat.blt p (n + 1) = false := by
          cases q : Nat.blt p (n + 1)
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le g2))
        have ne : Nat.beq p n = false := beq_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) g2))
        rw [b0, b1, ne]
        generalize cntS (fun j => P j && !Nat.beq p j) n = A
        cases P n <;> first | rfl | lib_nat

theorem memK_snoc (L : List (Prod Nat Bool)) (q : Prod Nat Bool) (j : Nat) :
    memK (L ++ [q]) j = (memK L j || Nat.beq q.1 j) := by
  cases h : memK L j
  · rw [memK_app_r j L [q] h]; show (Nat.beq q.1 j || false) = (false || Nat.beq q.1 j); cases Nat.beq q.1 j <;> rfl
  · rw [memK_app [q] j L h]; rfl

/-- free count after appending M: decreases by at most |M|. -/
theorem free_app (n : Nat) : ∀ (M L : List (Prod Nat Bool)),
    cntS (fun j => !memK L j) n ≤ cntS (fun j => !memK (L ++ M) j) n + M.length
  | [], L => by rw [LibAccACLin.app_nil]; exact Nat.le_refl _
  | q :: M, L => by
    have ih := free_app n M (L ++ [q])
    rw [app_assoc] at ih
    have e1 := one_less (fun j => !memK L j) q.1 n
    have e2 : cntS (fun j => (!memK L j) && !Nat.beq q.1 j) n = cntS (fun j => !memK (L ++ [q]) j) n :=
      cnt_congr _ _ n (fun j _ => by rw [memK_snoc]; cases memK L j <;> cases Nat.beq q.1 j <;> rfl)
    rw [e2] at e1
    have c1 : cond (Nat.blt q.1 n && !memK L q.1) 1 0 ≤ 1 := by cases (Nat.blt q.1 n && !memK L q.1) <;> decide
    rw [e1]
    show _ ≤ cntS (fun j => !memK (L ++ q :: M) j) n + (M.length + 1)
    refine Nat.le_trans (Nat.add_le_add ih c1) (Nat.le_of_eq ?_)
    show cntS (fun j => !memK (L ++ q :: M) j) n + M.length + 1 = cntS (fun j => !memK (L ++ q :: M) j) n + (M.length + 1)
    generalize cntS (fun j => !memK (L ++ q :: M) j) n = A
    lib_nat

theorem free_zl (X : Nat → Bool) (n : Nat) : cntS (fun j => !memK (zl X n) j) n = cX X n := by
  rw [LibAccDep2Wire.cntS_eq]
  apply gsum_congr
  intro j hj
  show ind (!memK (zl X n) j) = ind (X j)
  rw [memK_zl, LibAccSignQ.blt_lt hj]
  cases X j <;> rfl

def isBadAO (X : Nat → Bool) (n : Nat) : LG → Bool
  | .md _ _ => false
  | .ao _ lits _ _ => badL X n lits

/-- **The final list is zl followed by at most #bad entries.** -/
theorem ka_split (X : Nat → Bool) (n : Nat) (G : Nat → LG) : ∀ i,
    ∃ M, KA X n G i = zl X n ++ M ∧ M.length ≤ cntS (fun t => isBadAO X n (G t)) i
  | 0 => ⟨[], (LibAccACLin.app_nil _).symm, Nat.le_refl 0⟩
  | i + 1 => by
    match ka_split X n G i with
    | ⟨M, hM, hl⟩ =>
      show ∃ M', stepA X n (KA X n G i) (G i) = zl X n ++ M' ∧ M'.length ≤ cntS (fun t => isBadAO X n (G t)) i
        + cond (isBadAO X n (G i)) 1 0
      rw [hM]
      cases hG : G i with
      | md a h => exact ⟨M, rfl, Nat.le_trans hl (Nat.le_add_right _ _)⟩
      | ao b lits u v =>
        show ∃ M', cond (badL X n lits) (optApp (zl X n ++ M) (pickL (zl X n ++ M) b lits)) (zl X n ++ M) = zl X n ++ M'
          ∧ M'.length ≤ cntS (fun t => isBadAO X n (G t)) i + cond (badL X n lits) 1 0
        cases badL X n lits
        · exact ⟨M, rfl, Nat.le_trans hl (Nat.le_add_right _ _)⟩
        · cases pickL (zl X n ++ M) b lits with
          | none => exact ⟨M, rfl, Nat.le_trans hl (Nat.le_add_right _ _)⟩
          | some q =>
            refine ⟨M ++ [q], app_assoc _ _ _, ?_⟩
            rw [len_app2]
            exact Nat.add_le_add_right hl 1

/-- **Free positions after killing:** |free| + #bad AND/OR gates ≥ |X|. -/
theorem free_ge (X : Nat → Bool) (n : Nat) (G : Nat → LG) (r : Nat) :
    cX X n ≤ cntS (fun j => !memK (KA X n G r) j) n + cntS (fun t => isBadAO X n (G t)) r := by
  match ka_split X n G r with
  | ⟨M, hM, hl⟩ =>
    rw [← free_zl X n, hM]
    exact Nat.le_trans (free_app n M (zl X n)) (Nat.add_le_add_left hl _)

end LibAccAOCount

#print axioms LibAccAOCount.cnt_congr
#print axioms LibAccAOCount.one_less
#print axioms LibAccAOCount.memK_snoc
#print axioms LibAccAOCount.free_app
#print axioms LibAccAOCount.free_zl
#print axioms LibAccAOCount.ka_split
#print axioms LibAccAOCount.free_ge
