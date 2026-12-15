/-
  hodge/KPtNN.lean — HODGE goal HC-T1c-f1f (the diamond from the barycentric coordinates): every coordinate of a
  point kPoint V s t of |K| is >= 0 when t is in the standard simplex, and |x| = x+ + (−x)+ (hodge/KPtUp.pp), so
  over an upper simplex (kPoint = Fv q, hodge/KPtUp) the pole coordinate 1 − Σ (x+ + (−x)+) >= 0 gives
  |q1| + |q2| <= 1 and hence |q|^2 <= 1, the hypothesis of hodge/InjUp2 — without a case split over the simplices.
    mem_map_ex, nthD_mem_or        list helpers (no propext)
    bary_nn, fold_nn, kpoint_nn    every coordinate of kPoint is >= 0
    pp_pair_nn, pp_pair_sq         x+ + (−x)+ >= 0 and (x+ + (−x)+)^2 = x^2
    diam_pp                        1 − Σ (x+ + (−x)+) >= 0  ⇒  1 − |q|^2 >= 0
  Lean 4 core plus hodge/KPtUp, hodge/PpLip, hodge/QLe. Proofs by hand.
-/
import hodge.KPtUp
import hodge.PpLip
import hodge.QLe

namespace KPtNN
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing KPtUp

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem mem_map_ex {α β : Type} (f : α → β) (b : β) : ∀ l : List α, b ∈ l.map f → ∃ a, a ∈ l ∧ f a = b
  | [], h => nomatch h
  | a :: l, h => by
    have h2 : b ∈ f a :: l.map f := h
    cases h2 with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨a', ha', e⟩ := mem_map_ex f b l h'
      exact ⟨a', List.Mem.tail _ ha', e⟩

theorem nthD_mem_or {α : Type} (d : α) : ∀ (l : List α) (i : Nat), nthD l i d ∈ l ∨ nthD l i d = d
  | [], _ => Or.inr rfl
  | _ :: _, 0 => Or.inl (List.Mem.head _)
  | _ :: l, i + 1 => by
    cases nthD_mem_or d l i with
    | inl h => exact Or.inl (List.Mem.tail _ h)
    | inr h => exact Or.inr h

theorem bary_nn (d : Nat) (t : List Q) (h : InSimplex d t) (i : Nat) : ratPos.nn (nthD (bary t) i zeroQ) := by
  cases nthD_mem_or zeroQ (bary t) i with
  | inr e =>
    rw [e]
    exact nn_z
  | inl hm =>
    generalize nthD (bary t) i zeroQ = x at hm ⊢
    have hm2 : x ∈ subQ oneQ (sumQL t) :: t := hm
    cases hm2 with
    | head => exact QLe.nn_sub_of_le h.2.2
    | tail _ hm' =>
      have t1 := QLe.nn_sub_of_le (h.2.1 _ hm')
      have e : subQ x zeroQ = x := by
        show A x (N ratR.zero) = x
        lib_ring
      rw [e] at t1
      exact t1

theorem fold_nn (s : Simp) (b : List Q) (v : Nat) (hb : ∀ i, ratPos.nn (nthD b i zeroQ)) :
    ∀ (l : List Nat) (acc : Q), ratPos.nn acc →
      ratPos.nn (l.foldl (fun a i => if nthD s i 0 = v then nthD b i zeroQ else a) acc)
  | [], _, h => h
  | i :: l, acc, h => by
    show ratPos.nn (l.foldl (fun a i => if nthD s i 0 = v then nthD b i zeroQ else a)
      (if nthD s i 0 = v then nthD b i zeroQ else acc))
    apply fold_nn s b v hb l
    cases Nat.decEq (nthD s i 0) v with
    | isTrue e =>
      rw [ite_eq_left e]
      exact hb i
    | isFalse e =>
      rw [ite_eq_right e]
      exact h

/-- **Every coordinate of a point of |K| is >= 0.** -/
theorem kpoint_nn (V d : Nat) (s : Simp) (t : List Q) (h : InSimplex d t) (x : Q) (hx : x ∈ kPoint V s t) :
    ratPos.nn x := by
  obtain ⟨v, _, e⟩ := mem_map_ex _ x (List.range V) hx
  rw [← e]
  exact fold_nn s (bary t) v (bary_nn d t h) (List.range s.length) zeroQ nn_z

theorem nth_nn (V d : Nat) (s : Simp) (t : List Q) (h : InSimplex d t) (i : Nat) :
    ratPos.nn (nthD (kPoint V s t) i zeroQ) := by
  cases nthD_mem_or zeroQ (kPoint V s t) i with
  | inl hm => exact kpoint_nn V d s t h _ hm
  | inr e =>
    rw [e]
    exact nn_z

theorem pp_pair (x : Q) :
    (pp x = x ∧ pp (N x) = ratR.zero ∧ ratPos.nn x) ∨ (pp x = ratR.zero ∧ pp (N x) = N x ∧ ratPos.nn (N x)) := by
  cases BleOf.ble_cases zeroQ x with
  | inl h =>
    have hx : ratPos.nn x := PpLip.nn_of_ble x h.2
    exact Or.inl ⟨pp_pos x x rfl hx, pp_zero (N x) x rfl hx, hx⟩
  | inr h =>
    have hx : ratPos.nn (N x) := PpLip.nn_of_ble' x h.2
    have e : pp x = ratR.zero := by
      show ppB (bleQ zeroQ x) x = ratR.zero
      rw [h.1]
      rfl
    exact Or.inr ⟨e, pp_pos (N x) (N x) rfl hx, hx⟩

theorem pp_pair_nn (x : Q) : ratPos.nn (A (pp x) (pp (N x))) := by
  cases pp_pair x with
  | inl h =>
    rw [h.1, h.2.1]
    exact PpLip.nn_eq (by lib_ring : A x ratR.zero = x) h.2.2
  | inr h =>
    rw [h.1, h.2.1]
    exact PpLip.nn_eq (by lib_ring : A ratR.zero (N x) = N x) h.2.2

theorem pp_pair_sq (x : Q) : M (A (pp x) (pp (N x))) (A (pp x) (pp (N x))) = M x x := by
  cases pp_pair x with
  | inl h =>
    rw [h.1, h.2.1]
    lib_ring
  | inr h =>
    rw [h.1, h.2.1]
    lib_ring

/-- **The diamond in pp form gives |q|^2 <= 1.** -/
theorem diam_pp (q : GQ)
    (h : ratPos.nn (A ratR.one (N (A (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2))))))) :
    ratPos.nn (A ratR.one (N (gnorm2 q))) := by
  have e : A ratR.one (N (gnorm2 q))
      = A (M (A ratR.one (N (A (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2))))))
            (A ratR.one (A (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2))))))
          (M (A ratR.one ratR.one) (M (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2))))) := by
    show A ratR.one (N (A (M q.1 q.1) (M q.2 q.2))) = _
    rw [← pp_pair_sq q.1, ← pp_pair_sq q.2]
    lib_ring
  rw [e]
  have p1 := pp_pair_nn q.1
  have p2 := pp_pair_nn q.2
  exact ratPos.nn_add _ _
    (ratPos.nn_mul _ _ h (ratPos.nn_add _ _ one_nn (ratPos.nn_add _ _ p1 p2)))
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_mul _ _ p1 p2))

end KPtNN

#print axioms KPtNN.mem_map_ex
#print axioms KPtNN.nthD_mem_or
#print axioms KPtNN.bary_nn
#print axioms KPtNN.fold_nn
#print axioms KPtNN.kpoint_nn
#print axioms KPtNN.nth_nn
#print axioms KPtNN.pp_pair
#print axioms KPtNN.pp_pair_nn
#print axioms KPtNN.pp_pair_sq
#print axioms KPtNN.diam_pp
