/-
  ns/Kuhn19.lean — T37 goal NS-CN1c-3 (list tools for the top-face correspondence): the unique index of a label
  counted once, injectivity of b ↦ b ++ [c], and the last entry of a list of length m + 1.
    idx_one      cnt v L = 1 ⇒ idxA v L 0 = [j] with j < |L| and L_j = v
    topI         the first index carrying the label v (topI_spec, topI_uniq)
    snoc_inj     b ++ [c] = b' ++ [c] ⇒ b = b'
    last_at      lastL b = atN b m for |b| = m + 1
  Lean 4 core plus ns/Kuhn12. Proofs by hand.
-/
import ns.Kuhn12

namespace Kuhn19
open Kuhn3 Kuhn4 Kuhn5 Kuhn12

/-- **A label counted once sits at exactly one index.** -/
theorem idx_one (v : Nat) (L : List Nat) (h : cnt v L = 1) :
    ∃ j, idxA v L 0 = [j] ∧ j < L.length ∧ atN L j = v := by
  have hl : (idxA v L 0).length = 1 := (idx_len v L 0).trans h
  revert hl
  cases hL : idxA v L 0 with
  | nil => intro c; exact Nat.noConfusion c
  | cons j rest =>
    cases rest with
    | cons _ _ => intro c; exact Nat.noConfusion (Nat.succ.inj c)
    | nil =>
      intro _
      have hm : j ∈ idxA v L 0 := by rw [hL]; exact List.Mem.head _
      obtain ⟨m, hjm, hlt, hat⟩ := idx_val v L 0 j hm
      rw [Nat.zero_add] at hjm
      rw [hjm]
      exact ⟨m, rfl, hlt, hat⟩

/-- The first index carrying the label v (0 if none). -/
def topI (v : Nat) (L : List Nat) : Nat :=
  match idxA v L 0 with
  | [] => 0
  | j :: _ => j

theorem topI_spec (v : Nat) (L : List Nat) (h : cnt v L = 1) : topI v L < L.length ∧ atN L (topI v L) = v := by
  obtain ⟨j, hj, hlt, hat⟩ := idx_one v L h
  have e : topI v L = j := by
    unfold topI
    rw [hj]
  rw [e]
  exact ⟨hlt, hat⟩

/-- **The index of a label counted once is unique.** -/
theorem topI_uniq (v : Nat) (L : List Nat) (h : cnt v L = 1) (i : Nat) (hi : i < L.length) (hv : atN L i = v) :
    i = topI v L := by
  obtain ⟨j, hj, _, _⟩ := idx_one v L h
  have e : topI v L = j := by
    unfold topI
    rw [hj]
  have hm : i ∈ idxA v L 0 := by
    have m := idx_mem L 0 i hi
    rw [Nat.zero_add, hv] at m
    exact m
  rw [hj] at hm
  rw [e]
  cases hm with
  | head => rfl
  | tail _ h' => exact nomatch h'

theorem snoc_inj (c : Nat) : ∀ (b b' : List Nat), b ++ [c] = b' ++ [c] → b = b'
  | [], [], _ => rfl
  | [], _ :: [], h => nomatch (List.cons.inj h).2
  | [], _ :: _ :: _, h => nomatch (List.cons.inj h).2
  | _ :: [], [], h => nomatch (List.cons.inj h).2
  | _ :: _ :: _, [], h => nomatch (List.cons.inj h).2
  | x :: b, y :: b', h => by
    have h1 := List.cons.inj h
    rw [h1.1, snoc_inj c b b' h1.2]

theorem last_at : ∀ (m : Nat) (b : List Nat), b.length = m + 1 → lastL b = atN b m
  | _, [], h => Nat.noConfusion h
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | _ + 1, [_], h => Nat.noConfusion (Nat.succ.inj h).symm
  | m + 1, _ :: y :: r, h => last_at m (y :: r) (Nat.succ.inj h)

end Kuhn19

#print axioms Kuhn19.idx_one
#print axioms Kuhn19.topI
#print axioms Kuhn19.topI_spec
#print axioms Kuhn19.topI_uniq
#print axioms Kuhn19.snoc_inj
#print axioms Kuhn19.last_at
