/-
  ns/Kuhn14.lean — T37 goal NS-CN1c-3 (fixed points of the facet-neighbour map): a valid configuration (b, ps, i)
  is fixed by nb exactly on the boundary of the box {0, …, M}ⁿ:
    i = 0 and either n = 0 or the first direction p has b_p + 1 = M   (the facet lies in x_p = M), or
    0 < i = n and the last direction q has b_q = 0                    (the facet lies in x_q = 0).
  Inside, nb moves the configuration (the swap of two distinct directions changes the list).
    at_swap      entry j of swapAt l j is entry j + 1 of l
    perm_at_ne   distinct positions of a permutation of 0, …, n − 1 carry distinct entries
    nb_fix       the classification above
  Lean 4 core plus ns/Kuhn10, ns/Kuhn12. Proofs by hand.
-/
import ns.Kuhn10
import ns.Kuhn12

namespace Kuhn14
open Kuhn3 Kuhn4 Kuhn5 Kuhn8 Kuhn9 Kuhn10 Kuhn12

theorem at_swap : ∀ (l : List Nat) (j : Nat), j + 1 < l.length → atN (swapAt l j) j = atN l (j + 1)
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | [_], j, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero j)
  | _ :: _ :: _, 0, _ => rfl
  | _ :: y :: r, j + 1, h => at_swap (y :: r) j (Nat.le_of_succ_le_succ h)

theorem one_mem {i j : Nat} : ∀ L : List Nat, L.length = 1 → i ∈ L → j ∈ L → i = j
  | [], c, _, _ => Nat.noConfusion c
  | _ :: _ :: _, c, _, _ => Nat.noConfusion (Nat.succ.inj c)
  | [w], _, hi, hj => by
    cases hi with
    | head =>
      cases hj with
      | head => rfl
      | tail _ h => nomatch h
    | tail _ h => nomatch h

/-- **Distinct positions of a permutation carry distinct entries.** -/
theorem perm_at_ne (n : Nat) (ps : List Nat) (hc : ∀ k, cnt k ps = cnt k (rngD n)) (i j : Nat)
    (hi : i < ps.length) (hj : j < ps.length) (he : atN ps i = atN ps j) : i = j := by
  have h1 : 0 < cnt (atN ps i) (rngD n) := by
    rw [← hc (atN ps i), ← idx_len (atN ps i) ps 0]
    have m := idx_mem ps 0 i hi
    revert m
    cases idxA (atN ps i) ps 0 with
    | nil => intro m; exact nomatch m
    | cons _ _ => intro _; exact Nat.succ_pos _
  have c1 : (idxA (atN ps i) ps 0).length = 1 := by
    rw [idx_len, hc, cnt_rngD_lt _ n (lt_of_cnt _ n h1)]
  have mi : i ∈ idxA (atN ps i) ps 0 := by
    have m := idx_mem ps 0 i hi
    rw [Nat.zero_add] at m
    exact m
  have mj : j ∈ idxA (atN ps i) ps 0 := by
    have m := idx_mem ps 0 j hj
    rw [Nat.zero_add, ← he] at m
    exact m
  exact one_mem _ c1 mi mj

theorem third_ne {x y : List Nat × List Nat × Nat} (h : x = y) : x.2.2 = y.2.2 := congrArg (fun z => z.2.2) h

theorem lt_of_le_ne {a b : Nat} (h : a ≤ b) (hn : Nat.beq a b = false) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl l => exact l
  | inr g =>
    have e : a = b := Nat.le_antisymm h g
    rw [e, beq_self] at hn
    exact Bool.noConfusion hn

theorem ne_succ : ∀ j : Nat, j ≠ j + 1
  | 0 => fun e => Nat.noConfusion e
  | j + 1 => fun e => ne_succ j (Nat.succ.inj e)

/-- **Fixed points of the facet-neighbour map.** -/
theorem nb_fix (M n : Nat) (b ps : List Nat) (i : Nat) (hv : Valid M n (b, ps, i)) (h : nb M (b, ps, i) = (b, ps, i)) :
    (i = 0 ∧ (ps = [] ∨ ∃ p r, ps = p :: r ∧ Nat.blt (atN b p + 1) M = false))
    ∨ (0 < i ∧ i = ps.length ∧ atN b (lastL ps) = 0) := by
  match i, ps, hv, h with
  | 0, [], _, _ => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | 0, p :: r, _, h =>
    have e : nb M (b, p :: r, 0) = (match Nat.blt (atN b p + 1) M with
      | true => (incAt b p, r ++ [p], r.length + 1)
      | false => (b, p :: r, 0)) := rfl
    rw [e] at h
    revert h
    cases hb : Nat.blt (atN b p + 1) M with
    | true => intro h; exact Nat.noConfusion (third_ne h)
    | false => intro _; exact Or.inl ⟨rfl, Or.inr ⟨p, r, rfl, hb⟩⟩
  | j + 1, ps, hv, h =>
    have e : nb M (b, ps, j + 1) = (match Nat.beq (j + 1) ps.length with
      | true =>
        match atN b (lastL ps) with
        | 0 => (b, ps, j + 1)
        | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
      | false => (b, swapAt ps j, j + 1)) := rfl
    rw [e] at h
    revert h
    cases hq : Nat.beq (j + 1) ps.length with
    | true =>
      cases ha : atN b (lastL ps) with
      | zero => intro _; exact Or.inr ⟨Nat.succ_pos j, eq_of_beq _ _ hq, rfl⟩
      | succ _ => intro h; exact Nat.noConfusion (third_ne h)
    | false =>
      intro h
      have hs : swapAt ps j = ps := congrArg (fun z => z.2.1) h
      have hl : j + 1 < ps.length := lt_of_le_ne (by rw [hv.2.2.2.1]; exact hv.2.2.2.2) hq
      have ea : atN ps j = atN ps (j + 1) := by
        rw [← at_swap ps j hl, hs]
      exact absurd (perm_at_ne n ps hv.2.2.1 j (j + 1) (Nat.lt_of_succ_lt hl) hl ea) (ne_succ j)

end Kuhn14

#print axioms Kuhn14.at_swap
#print axioms Kuhn14.one_mem
#print axioms Kuhn14.perm_at_ne
#print axioms Kuhn14.third_ne
#print axioms Kuhn14.lt_of_le_ne
#print axioms Kuhn14.ne_succ
#print axioms Kuhn14.nb_fix
