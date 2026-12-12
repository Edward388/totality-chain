/-
  lang/Flatten — listing a doubly indexed family in one sequence (LGL P2d-0, T4, the roots of the norm).
  cat r s p lists r_0, …, r_(p−1) and then s_0, s_1, …; flat β d n lists the blocks β_(k,·) (k < n) of length d.
  Decoding without division: for a < d + … + d (n times, lang/MonicD.dsum) there are k < n, j < d with
      a = dsum d k + j   and   flat β d n a = β k j.                                                (flat_dec)
    cat, cat_lt, cat_ge, le_ex, add_lt_cancel, add_assoc', flat, flat_dec
  Lean 4 core plus lang/MonicD; proofs by hand, no axioms.
-/
import lang.MonicD

namespace Flatten

open MonicD (dsum)

variable {T : Type}

/-- r_0, …, r_(p−1), then s. -/
def cat (r s : Nat → T) : Nat → Nat → T
  | 0, a => s a
  | _ + 1, 0 => r 0
  | p + 1, a + 1 => cat (fun i => r (i + 1)) s p a

theorem cat_lt : ∀ (p : Nat) (r s : Nat → T) (a : Nat), a < p → cat r s p a = r a
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _ => rfl
  | p + 1, r, s, a + 1, h => cat_lt p (fun i => r (i + 1)) s a (Nat.lt_of_succ_lt_succ h)

theorem cat_ge : ∀ (p : Nat) (r s : Nat → T) (a : Nat), cat r s p (p + a) = s a
  | 0, _, s, a => congrArg s (Nat.zero_add a)
  | p + 1, r, s, a => by
    rw [Nat.succ_add]
    exact cat_ge p (fun i => r (i + 1)) s a

theorem le_ex (d : Nat) : ∀ a : Nat, d ≤ a → Exists fun a' => a = d + a'
  | _, Nat.le.refl => ⟨0, rfl⟩
  | _, Nat.le.step h => by
    cases le_ex d _ h with
    | intro a' ha => exact ⟨a' + 1, congrArg Nat.succ ha⟩

theorem add_lt_cancel : ∀ (d x y : Nat), d + x < d + y → x < y
  | 0, x, y, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | d + 1, x, y, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_lt_cancel d x y (Nat.lt_of_succ_lt_succ h)

theorem add_assoc' (a b : Nat) : ∀ c : Nat, a + (b + c) = a + b + c
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc' a b c)

/-- the blocks β_(k,·), k < n, of length d, one after another. -/
def flat (β : Nat → Nat → T) (d : Nat) : Nat → Nat → T
  | 0, _ => β 0 0
  | n + 1, a => cat (β 0) (flat (fun k => β (k + 1)) d n) d a

/-- **decoding**: a < dsum d n gives its block k and place j. -/
theorem flat_dec (d : Nat) : ∀ (n : Nat) (β : Nat → Nat → T) (a : Nat), a < dsum d n →
    Exists fun k => Exists fun j => k < n ∧ j < d ∧ a = dsum d k + j ∧ flat β d n a = β k j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, β, a, h => by
    cases Nat.lt_or_ge a d with
    | inl hl => exact ⟨0, a, Nat.zero_lt_succ n, hl, (Nat.zero_add a).symm, cat_lt d (β 0) _ a hl⟩
    | inr hg =>
      cases le_ex d a hg with
      | intro a' ha =>
        have h' : a' < dsum d n := add_lt_cancel d a' (dsum d n) (by rw [← ha]; exact h)
        cases flat_dec d n (fun k => β (k + 1)) a' h' with
        | intro k hk => cases hk with
          | intro j hj => exact ⟨k + 1, j, Nat.succ_lt_succ hj.1, hj.2.1,
              by rw [ha, hj.2.2.1]; exact add_assoc' d (dsum d k) j,
              by
                show cat (β 0) (flat (fun k => β (k + 1)) d n) d a = β (k + 1) j
                rw [ha, cat_ge]
                exact hj.2.2.2⟩

end Flatten

#print axioms Flatten.cat
#print axioms Flatten.cat_lt
#print axioms Flatten.cat_ge
#print axioms Flatten.le_ex
#print axioms Flatten.add_lt_cancel
#print axioms Flatten.add_assoc'
#print axioms Flatten.flat
#print axioms Flatten.flat_dec
