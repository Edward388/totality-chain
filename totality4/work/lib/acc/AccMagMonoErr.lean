/-
  lib/acc/AccMagMonoErr.lean — T46 shared library, P vs NP cells 4 and 5' (work/PNP_MAG.md, q3 mono_free): one-sided
  (false-negative) errors of replaced OR gates stay one-sided through monotone AND/OR layers. Together with
  AccMagTopOr this is why the OR gates on a monotone path to the output are free for GAP-UNSAT, while gates under
  MOD/NOT need a union bound.
    MF, evM          monotone formulas over AND/OR and leaf values
    mono_le          every leaf of v' implies that of v  ⇒  evM v' f = true → evM v f = true   (no false positives)
    mono_ge          every leaf of v implies that of v'  ⇒  evM v f = true → evM v' f = true   (all hits kept)
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccMagMonoErr

/-- monotone formulas. -/
inductive MF where
  | lf : Nat → MF
  | an : MF → MF → MF
  | orr : MF → MF → MF

def evM (v : Nat → Bool) : MF → Bool
  | .lf i => v i
  | .an a b => evM v a && evM v b
  | .orr a b => evM v a || evM v b

theorem and_t {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true :=
  match x, y, h with
  | true, true, _ => ⟨rfl, rfl⟩

theorem or_t {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true :=
  match x, y, h with
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl

theorem and_mk {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by rw [hx, hy]; rfl

theorem or_l {x y : Bool} (hx : x = true) : (x || y) = true := by rw [hx]; rfl

theorem or_r {x y : Bool} (hy : y = true) : (x || y) = true := by
  cases x with
  | true => rfl
  | false => exact hy

/-- **Monotone layers keep one-sided errors one-sided.** -/
theorem mono_le (v v' : Nat → Bool) (h : ∀ i, v' i = true → v i = true) : ∀ f, evM v' f = true → evM v f = true
  | .lf i, hf => h i hf
  | .an a b, hf => match and_t hf with
    | ⟨ha, hb⟩ => and_mk (mono_le v v' h a ha) (mono_le v v' h b hb)
  | .orr a b, hf => match or_t hf with
    | Or.inl ha => or_l (mono_le v v' h a ha)
    | Or.inr hb => or_r (mono_le v v' h b hb)

theorem mono_ge (v v' : Nat → Bool) (h : ∀ i, v i = true → v' i = true) : ∀ f, evM v f = true → evM v' f = true :=
  mono_le v' v h

end LibAccMagMonoErr

#print axioms LibAccMagMonoErr.and_t
#print axioms LibAccMagMonoErr.or_t
#print axioms LibAccMagMonoErr.and_mk
#print axioms LibAccMagMonoErr.or_l
#print axioms LibAccMagMonoErr.or_r
#print axioms LibAccMagMonoErr.mono_le
#print axioms LibAccMagMonoErr.mono_ge
