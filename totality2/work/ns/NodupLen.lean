/-
  ns/NodupLen.lean — T37 cycle 944 (goal G624c, piece 3): the pigeonhole bound for lists.
  A duplicate-free list whose members all lie in a list L is no longer than L:
    Pairwise (· ≠ ·) l,  (∀ x ∈ l, x ∈ L)  ⟹  l.length ≤ L.length.
  Used to count Fourier modes in a cube of the lattice (|k|_∞ ≤ n gives at most (2n+1)³ distinct modes),
  which turns the weighted sum Σ_p |k_p|^{-4} over any set of distinct modes into a bound independent of N.

  Lean 4 core only (own removal function, hand proofs).
-/

namespace NodupLen

variable {α : Type} [DecidableEq α]

/-- remove the first occurrence of x -/
def rem (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: rem x ys

theorem rem_len (x : α) : ∀ (L : List α), x ∈ L → (rem x L).length + 1 = L.length
  | [], h => nomatch h
  | y :: ys, h => by
    show (if y = x then ys else y :: rem x ys).length + 1 = ys.length + 1
    by_cases e : y = x
    · rw [ite_eq_left e]
    · rw [ite_eq_right e]
      have hx : x ∈ ys := by
        cases h with
        | head => exact absurd rfl e
        | tail _ h' => exact h'
      show (rem x ys).length + 1 + 1 = ys.length + 1
      rw [rem_len x ys hx]

theorem mem_rem (x : α) : ∀ (L : List α) (y : α), y ∈ L → y ≠ x → y ∈ rem x L
  | [], _, h, _ => nomatch h
  | z :: zs, y, h, hyx => by
    show y ∈ (if z = x then zs else z :: rem x zs)
    by_cases e : z = x
    · rw [ite_eq_left e]
      cases h with
      | head => exact absurd e hyx
      | tail _ h' => exact h'
    · rw [ite_eq_right e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_rem x zs y h' hyx)

theorem len_le : ∀ (l L : List α), List.Pairwise (fun a b => a ≠ b) l → (∀ x, x ∈ l → x ∈ L) →
    l.length ≤ L.length
  | [], L, _, _ => Nat.zero_le _
  | x :: xs, L, hp, hs => by
    cases hp with
    | cons hx hxs =>
      have hxL : x ∈ L := hs x (List.Mem.head _)
      have sub : ∀ y, y ∈ xs → y ∈ rem x L := fun y hy =>
        mem_rem x L y (hs y (List.Mem.tail _ hy)) (fun e => hx y hy e.symm)
      have ih := len_le xs (rem x L) hxs sub
      show xs.length + 1 ≤ L.length
      rw [← rem_len x L hxL]
      exact Nat.succ_le_succ ih

end NodupLen

#print axioms NodupLen.rem_len
#print axioms NodupLen.mem_rem
#print axioms NodupLen.len_le
