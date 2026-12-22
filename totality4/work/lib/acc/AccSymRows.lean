/-
  lib/acc/AccSymRows.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 91 in Lean: the two-party
  row bound of SYM∘AND. Splitting every AND into its x-part and y-part, a SYM∘AND of size s computes
  F x y = h(<u(x), v(y)>), so each row of F depends only on the code u(x) < 2^s. Hence N pairwise different rows force
  N ≤ 2^s (sym_rows, from LibPigeonhole.inj_le), and the equality matrix on N rows needs 2^s ≥ N (eq_rows).
  This is the sum-protocol bound of the index row "NOF, sum protocols, lifting" (walls W6, W7), written as a theorem.
    sym_rows, beq_self, beq_true, eq_rows
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pigeonhole

namespace LibAccSymRows

/-- **Rows that depend only on a code below M: at most M pairwise different rows.** -/
theorem sym_rows (N M : Nat) (u : Nat → Nat) (F : Nat → Nat → Bool) (hu : ∀ i, i < N → u i < M)
    (hf : ∀ i i', u i = u i' → ∀ j, F i j = F i' j)
    (hd : ∀ i i', i < N → i' < N → i ≠ i' → ∃ j, F i j ≠ F i' j) : N ≤ M :=
  LibPigeonhole.inj_le N M u hu (fun i i' hi hi' he =>
    match Nat.decEq i i' with
    | isTrue h => h
    | isFalse h => match hd i i' hi hi' h with
      | ⟨j, hj⟩ => absurd (hf i i' he j) hj)

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_true : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq_true a b h)

/-- **The equality matrix: N rows need at least N codes.** -/
theorem eq_rows (N M : Nat) (u : Nat → Nat) (hu : ∀ i, i < N → u i < M)
    (hf : ∀ i i', u i = u i' → ∀ j, Nat.beq i j = Nat.beq i' j) : N ≤ M :=
  sym_rows N M u (fun i j => Nat.beq i j) hu hf (fun i _ _ _ h => ⟨i, fun e => h (beq_true _ _ (e.symm.trans (beq_self i))).symm⟩)

end LibAccSymRows

#print axioms LibAccSymRows.sym_rows
#print axioms LibAccSymRows.beq_self
#print axioms LibAccSymRows.beq_true
#print axioms LibAccSymRows.eq_rows
