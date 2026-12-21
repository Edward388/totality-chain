/-
  lib/acc/AccEwQSplit.lean — T46 shared library, P vs NP cell 3/4 (EW_qp, window 5 target 2026-12-20 10:58): the case
  split of the easy-witness argument at one input, by finite search (no excluded middle). A description decoder
  E : List Bool → List Bool (Pnp824.ExA m F x in window 5's frame) and a Boolean witness test Wt (outBit of the verifier
  in WitQ) are given; descriptions have length ≤ N (qpC c a |x|).
    upToL, upTo_complete      all bit lists of length ≤ N
    ew_split                  either some description of length ≤ N decodes to a witness (the easy case, EasyAccQ at x),
                              or no description of length ≤ N decodes to a witness
    hard_of_split             in the second case every witness w is hard: no description of length ≤ N decodes to w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspSearch

namespace LibAccEwQSplit
open LibAccMcsp LibAccMcspSearch

/-- all bit lists of length ≤ N. -/
def upToL : Nat → List (List Bool)
  | 0 => bitsL 0
  | N + 1 => bitsL (N + 1) ++ upToL N

theorem mem_bits_len : ∀ (n : Nat) (a : List Bool), a.length = n → Mem a (bitsL n)
  | _, a, h => by subst h; exact bits_complete a

theorem upTo_complete : ∀ (N : Nat) (a : List Bool), a.length ≤ N → Mem a (upToL N)
  | 0, a, h => mem_bits_len 0 a (Nat.le_antisymm h (Nat.zero_le _))
  | N + 1, a, h => match Nat.lt_or_ge a.length (N + 1) with
    | Or.inl hl => mem_app_r _ _ _ (upTo_complete N a (Nat.le_of_lt_succ hl))
    | Or.inr hg => mem_app_l _ _ _ (mem_bits_len (N + 1) a (Nat.le_antisymm h hg))

theorem len_of_bits : ∀ (n : Nat) (a : List Bool), Mem a (bitsL n) → a.length = n
  | 0, a, h => match h with
    | Or.inl e => by subst e; rfl
    | Or.inr h' => nomatch h'
  | n + 1, a, h => match mem_app a _ _ h with
    | Or.inl h1 => match mem_map_inv (List.cons false) a _ h1 with
      | ⟨b, hb, e⟩ => by subst e; exact congrArg (· + 1) (len_of_bits n b hb)
    | Or.inr h1 => match mem_map_inv (List.cons true) a _ h1 with
      | ⟨b, hb, e⟩ => by subst e; exact congrArg (· + 1) (len_of_bits n b hb)

theorem upTo_len : ∀ (N : Nat) (a : List Bool), Mem a (upToL N) → a.length ≤ N
  | 0, a, h => Nat.le_of_eq (len_of_bits 0 a h)
  | N + 1, a, h => match mem_app a _ _ h with
    | Or.inl h1 => Nat.le_of_eq (len_of_bits (N + 1) a h1)
    | Or.inr h1 => Nat.le_succ_of_le (upTo_len N a h1)

/-- **The split at one input.** -/
theorem ew_split (E : List Bool → List Bool) (Wt : List Bool → Bool) (N : Nat) :
    (∃ d, d.length ≤ N ∧ Wt (E d) = true) ∨ (∀ d, d.length ≤ N → Wt (E d) = false) := by
  cases h : anyL (fun d => Wt (E d)) (upToL N) with
  | true => exact match any_true _ _ h with
    | ⟨d, hm, hd⟩ => Or.inl ⟨d, upTo_len N d hm, hd⟩
  | false =>
    refine Or.inr (fun d hd => ?_)
    cases hw : Wt (E d) with
    | false => rfl
    | true =>
      have := any_of (fun d => Wt (E d)) d hw _ (upTo_complete N d hd)
      rw [h] at this; exact Bool.noConfusion this

/-- **The hard case**: no short description decodes to any witness. -/
theorem hard_of_split (E : List Bool → List Bool) (Wt : List Bool → Bool) (N : Nat)
    (h : ∀ d, d.length ≤ N → Wt (E d) = false) (w : List Bool) (hw : Wt w = true) :
    ∀ d, d.length ≤ N → E d ≠ w :=
  fun d hd e => by rw [← e, h d hd] at hw; exact Bool.noConfusion hw

end LibAccEwQSplit

#print axioms LibAccEwQSplit.mem_bits_len
#print axioms LibAccEwQSplit.upTo_complete
#print axioms LibAccEwQSplit.len_of_bits
#print axioms LibAccEwQSplit.upTo_len
#print axioms LibAccEwQSplit.ew_split
#print axioms LibAccEwQSplit.hard_of_split
