/-
  lib/acc/AccOddCore.lean — T46 shared library, P vs NP cell 5' (round 1263, ladder J3 core of odd_dep).
  odd_core: for k > r ternary coefficient vectors c 0, ..., c (k-1) on r coordinates, some c j has even weight, or
  for some j <> j' the sum or difference of c j and c j' has odd weight (oddB). Otherwise the 2k binary rows
  X (c j), Y (c j) of length 2r have identity Gram matrix mod 2 (AccTernPar), contradicting AccGramF2.gram_le.
  In the systematic form v_j = sum c j i v_i this gives a signed dependency with odd support.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTernPar
namespace LibAccOddCore
open LibMod (md)
open LibAccTernPar (wt ad3 sb3 X Y ip par_add par_sub ip_self ip_selfY ip_cross ip_YY ip_comm blt_t blt_f sub_rt)
open LibAccGramF2 (gram gram_le two_pos)

def anyN (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => anyN f k || f k

theorem anyN_false (f : Nat → Bool) : ∀ k : Nat, anyN f k = false → ∀ j, j < k → f j = false
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h2 := LibAccIndepGreedy.or_false_l h
    cases Nat.lt_or_ge j k with
    | inl l => exact anyN_false f k h2.1 j l
    | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) g]; exact h2.2

theorem anyN_true (f : Nat → Bool) : ∀ k : Nat, anyN f k = true → ∃ j, j < k ∧ f j = true
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    cases hf : f k
    · have h' : anyN f k = true := by
        cases ha : anyN f k
        · rw [show anyN f (k + 1) = (anyN f k || f k) from rfl, ha, hf] at h; exact Bool.noConfusion h
        · rfl
      obtain ⟨j, hj, e⟩ := anyN_true f k h'
      exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
    · exact ⟨k, Nat.lt_succ_self k, hf⟩

/-- Some coefficient vector has even weight, or some pair has a sum or difference of odd weight. -/
def oddB (c : Nat → Nat → Nat) (r k : Nat) : Bool :=
  anyN (fun j => Nat.beq (md 2 (wt (c j) r)) 0) k ||
  anyN (fun j => anyN (fun j' => !Nat.beq j j' && (Nat.beq (md 2 (wt (ad3 (c j) (c j')) r)) 1 ||
    Nat.beq (md 2 (wt (sb3 (c j) (c j')) r)) 1)) k) k

/-- Rows: X of c i for i < k, Y of c (i - k) after. -/
def rows (c : Nat → Nat → Nat) (r k i : Nat) : Nat → Nat :=
  cond (Nat.blt i k) (X (c i) r) (Y (c (i - k)) r)

theorem md2_lt (a : Nat) : md 2 a < 2 := LibMod.md_lt two_pos a

theorem bit_cases (a : Nat) (h : Nat.beq (md 2 a) 0 = false) : md 2 a = 1 := by
  have hl := md2_lt a
  generalize md 2 a = b at *
  match b, hl, h with
  | 0, _, h => exact Bool.noConfusion h
  | 1, _, _ => rfl
  | k + 2, hl, _ => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)) (Nat.not_lt_zero k)

theorem bit0_of (a : Nat) (h : Nat.beq (md 2 a) 1 = false) : md 2 a = 0 := by
  have hl := md2_lt a
  generalize md 2 a = b at *
  match b, hl, h with
  | 0, _, _ => rfl
  | 1, _, h => exact Bool.noConfusion h
  | k + 2, hl, _ => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)) (Nat.not_lt_zero k)

theorem md3 (a b c : Nat) (ha : md 2 a = 1) (hb : md 2 b = 1) (hc : md 2 c = 0) : md 2 (c + a + b) = 0 := by
  rw [LibMod.md_add two_pos, LibMod.md_add two_pos c a, hc, ha, hb]; rfl

/-- **odd_core.** For k > r ternary coefficient vectors c 0, ..., c (k-1) on r coordinates, oddB holds: some c j has
    even weight, or for some j <> j' the sum or the difference of c j and c j' has odd weight. -/
theorem odd_core (c : Nat → Nat → Nat) (r k : Nat) (h3 : ∀ j t, c j t < 3) (hk : r < k) : oddB c r k = true := by
  cases hb : oddB c r k
  · exfalso
    have h2 := LibAccIndepGreedy.or_false_l hb
    have hw : ∀ j, j < k → md 2 (wt (c j) r) = 1 := fun j hj => bit_cases _ (anyN_false _ k h2.1 j hj)
    have hp : ∀ j j', j < k → j' < k → j ≠ j' →
        md 2 (wt (ad3 (c j) (c j')) r) = 0 ∧ md 2 (wt (sb3 (c j) (c j')) r) = 0 := fun j j' hj hj' hne => by
      have e := anyN_false _ k (anyN_false _ k h2.2 j hj) j' hj'
      have ne : Nat.beq j j' = false := LibAccTypeWiresN.beq_ne hne
      rw [ne] at e
      have e2 := LibAccIndepGreedy.or_false_l e
      exact ⟨bit0_of _ e2.1, bit0_of _ e2.2⟩
    have ha : ∀ j t, t < r → c j t < 3 := fun j t _ => h3 j t
    -- inner products of rows
    have gXX : ∀ j j', j < k → j' < k → j ≠ j' → md 2 (ip (X (c j) r) (X (c j') r) (r + r)) = 0 := fun j j' hj hj' hne => by
      rw [← par_add _ _ r (ha j) (ha j')]; exact md3 _ _ _ (hw j hj) (hw j' hj') (hp j j' hj hj' hne).1
    have gXY : ∀ j j', j < k → j' < k → j ≠ j' → md 2 (ip (X (c j) r) (Y (c j') r) (r + r)) = 0 := fun j j' hj hj' hne => by
      rw [← par_sub _ _ r (ha j) (ha j')]; exact md3 _ _ _ (hw j hj) (hw j' hj') (hp j j' hj hj' hne).2
    have hM := gram_le (r + r) (k + k) (rows c r k)
      (fun i hi => by
        unfold gram rows
        cases Nat.lt_or_ge i k with
        | inl l =>
          rw [blt_t l]
          show md 2 (ip (X (c i) r) (X (c i) r) (r + r)) = 1
          rw [ip_self _ r (ha i)]; exact hw i l
        | inr g =>
          obtain ⟨d, hd⟩ := Nat.le.dest g
          rw [← hd, blt_f, sub_rt]
          show md 2 (ip (Y (c d) r) (Y (c d) r) (r + r)) = 1
          rw [ip_selfY _ r (ha d)]
          exact hw d (Nat.lt_of_add_lt_add_left (show k + d < k + k from hd ▸ hi)))
      (fun i i' hi hi' hne => by
        unfold gram rows
        cases Nat.lt_or_ge i k with
        | inl l =>
          rw [blt_t l]
          cases Nat.lt_or_ge i' k with
          | inl l' =>
            rw [blt_t l']; exact gXX i i' l l' hne
          | inr g' =>
            obtain ⟨d', hd'⟩ := Nat.le.dest g'
            rw [← hd', blt_f, sub_rt]
            have hd'k : d' < k := Nat.lt_of_add_lt_add_left (show k + d' < k + k from hd' ▸ hi')
            show md 2 (ip (X (c i) r) (Y (c d') r) (r + r)) = 0
            cases Nat.lt_or_ge i d' with
            | inl m => exact gXY i d' l hd'k (Nat.ne_of_lt m)
            | inr m =>
              cases Nat.lt_or_ge d' i with
              | inl m2 => exact gXY i d' l hd'k (Nat.ne_of_gt m2)
              | inr m2 => rw [Nat.le_antisymm m2 m]; exact ip_cross _ r (ha d')
        | inr g =>
          obtain ⟨d, hd⟩ := Nat.le.dest g
          rw [← hd, blt_f, sub_rt]
          have hdk : d < k := Nat.lt_of_add_lt_add_left (show k + d < k + k from hd ▸ hi)
          cases Nat.lt_or_ge i' k with
          | inl l' =>
            rw [blt_t l']
            show md 2 (ip (Y (c d) r) (X (c i') r) (r + r)) = 0
            rw [ip_comm]
            cases Nat.lt_or_ge i' d with
            | inl m => exact gXY i' d l' hdk (Nat.ne_of_lt m)
            | inr m =>
              cases Nat.lt_or_ge d i' with
              | inl m2 => exact gXY i' d l' hdk (Nat.ne_of_gt m2)
              | inr m2 => rw [Nat.le_antisymm m2 m]; exact ip_cross _ r (ha d)
          | inr g' =>
            obtain ⟨d', hd'⟩ := Nat.le.dest g'
            rw [← hd', blt_f, sub_rt]
            have hd'k : d' < k := Nat.lt_of_add_lt_add_left (show k + d' < k + k from hd' ▸ hi')
            show md 2 (ip (Y (c d) r) (Y (c d') r) (r + r)) = 0
            rw [ip_YY]
            exact gXX d d' hdk hd'k (fun e => hne (by rw [← hd, ← hd', e])))
    exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add hk hk) hM) (Nat.lt_irrefl _)
  · rfl

end LibAccOddCore

#print axioms LibAccOddCore.anyN_false
#print axioms LibAccOddCore.anyN_true
#print axioms LibAccOddCore.md2_lt
#print axioms LibAccOddCore.bit_cases
#print axioms LibAccOddCore.bit0_of
#print axioms LibAccOddCore.md3
#print axioms LibAccOddCore.odd_core
