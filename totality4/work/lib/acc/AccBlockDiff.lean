/-
  lib/acc/AccBlockDiff.lean — T46 shared library, P vs NP cell 5' (round 1103, step (1) of the block_unique plan,
  PNP_MAG 1102). Block residues a, the residue sum sU of the blocks in U, and bump a b (one more in block b): a bump
  outside U leaves the sum (sU_bump_out), inside U (b < K) adds one (sU_bump_in). So the block-b difference of a MOD_3
  gate on U vanishes when b is not in U (gate_diff_out) and is the gate dl phi when it is (gate_diff_in).
    sU, bump, beq_self, bump_ne, sU_bump_out, sU_bump_far, sU_bump_in, gate_diff_out, gate_diff_in
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubXor
namespace LibAccBlockDiff
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl)
open LibAccSubXor (ev ev_dl)

/-- the residue sum of the blocks in U among the first K. -/
def sU (U : Nat → Bool) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sU U a K + cond (U K) (a K) 0

/-- add one to block b. -/
def bump (a : Nat → Nat) (b : Nat) : Nat → Nat := fun j => cond (Nat.beq j b) (a j + 1) (a j)

theorem beq_self (b : Nat) : Nat.beq b b = true := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

theorem bump_ne (a : Nat → Nat) (b j : Nat) (h : Nat.beq j b = false) : bump a b j = a j := by
  unfold bump; rw [h]; rfl

/-- outside U, or beyond the first K blocks, a bump does not move the sum. -/
theorem sU_bump_out (U : Nat → Bool) (a : Nat → Nat) (b : Nat) (hU : U b = false) :
    ∀ K, sU U (bump a b) K = sU U a K
  | 0 => rfl
  | K + 1 => by
    show sU U (bump a b) K + cond (U K) (bump a b K) 0 = sU U a K + cond (U K) (a K) 0
    rw [sU_bump_out U a b hU K]
    cases e : Nat.beq K b with
    | false => rw [bump_ne a b K e]
    | true =>
      have : K = b := Nat.eq_of_beq_eq_true e
      subst this; rw [hU]; rfl

theorem sU_bump_far (U : Nat → Bool) (a : Nat → Nat) (b : Nat) : ∀ K, K ≤ b → sU U (bump a b) K = sU U a K
  | 0, _ => rfl
  | K + 1, h => by
    show sU U (bump a b) K + cond (U K) (bump a b K) 0 = sU U a K + cond (U K) (a K) 0
    have hK : Nat.beq K b = false := by
      cases e : Nat.beq K b with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ h) (Nat.not_succ_le_self b)
    rw [sU_bump_far U a b K (Nat.le_trans (Nat.le_succ K) h), bump_ne a b K hK]

/-- inside U (and b < K), a bump adds one to the sum. -/
theorem sU_bump_in (U : Nat → Bool) (a : Nat → Nat) (b : Nat) (hU : U b = true) :
    ∀ K, b < K → sU U (bump a b) K = sU U a K + 1
  | 0, h => absurd h (Nat.not_lt_zero b)
  | K + 1, h => by
    show sU U (bump a b) K + cond (U K) (bump a b K) 0 = sU U a K + cond (U K) (a K) 0 + 1
    cases e : Nat.beq K b with
    | true =>
      have : K = b := Nat.eq_of_beq_eq_true e
      subst this
      rw [sU_bump_far U a K K (Nat.le_refl K), hU]
      show sU U a K + bump a K K = sU U a K + a K + 1
      unfold bump; rw [beq_self K]; rfl
    | false =>
      have hb : b < K := by
        cases Nat.lt_or_ge b K with
        | inl h' => exact h'
        | inr h' =>
          have : b = K := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
          subst this; rw [beq_self] at e; exact Bool.noConfusion e
      rw [sU_bump_in U a b hU K hb, bump_ne a b K e]
      show sU U a K + 1 + cond (U K) (a K) 0 = sU U a K + cond (U K) (a K) 0 + 1
      generalize sU U a K = s; generalize cond (U K) (a K) 0 = q
      exact Nat.add_right_comm s 1 q

/-- **The block difference of one gate**: outside U it vanishes, inside U it is the gate dl phi. -/
theorem gate_diff_out (U : Nat → Bool) (t : T3) (a : Nat → Nat) (b K : Nat) (hU : U b = false) :
    xor (ev t (sU U (bump a b) K)) (ev t (sU U a K)) = false := by
  rw [sU_bump_out U a b hU K]; cases ev t (sU U a K) <;> rfl

theorem gate_diff_in (U : Nat → Bool) (t : T3) (a : Nat → Nat) (b K : Nat) (hU : U b = true) (hb : b < K) :
    xor (ev t (sU U (bump a b) K)) (ev t (sU U a K)) = ev (dl t) (sU U a K) := by
  rw [sU_bump_in U a b hU K hb, ev_dl]
  cases ev t (sU U a K) <;> cases ev t (sU U a K + 1) <;> rfl

end LibAccBlockDiff

#print axioms LibAccBlockDiff.beq_self
#print axioms LibAccBlockDiff.bump_ne
#print axioms LibAccBlockDiff.sU_bump_out
#print axioms LibAccBlockDiff.sU_bump_far
#print axioms LibAccBlockDiff.sU_bump_in
#print axioms LibAccBlockDiff.gate_diff_out
#print axioms LibAccBlockDiff.gate_diff_in
