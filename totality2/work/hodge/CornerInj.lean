/-
  hodge/CornerInj.lean — HODGE goal HC-T3d-2a (the lifting of corners is injective): for offsets below m,
      m c + j = m c' + j'  gives  c = c' and j = j'        (digit_uniq, base-m digits without division)
  and entrywise for lists (lift_inj): liftC m c j = liftC m c' j' with all four lists of the same length and all
  offsets below m gives c = c' and j = j'. So the lifted subcorners of distinct (corner, offset) pairs are distinct
  corners of the finer lattice (no double counting in the grouping of hodge/CornerLift).
    add_cancel_l, add_cancel_r   cancellation by hand (the core lemma uses propext)
    big_ne                       j < m is not m (c + 1) + j'
    digit_uniq, lift_inj         the statements
  Lean 4 core plus hodge/CornerLift. Proofs by hand.
-/
import hodge.CornerLift

namespace CornerInj
open Open.HodgeF CornerLift

theorem add_cancel_l : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | a + 1, b, c, h =>
    add_cancel_l a b c (Nat.succ.inj ((Nat.add_right_comm a b 1).trans (h.trans (Nat.add_right_comm a c 1).symm)))

theorem add_cancel_r (a b c : Nat) (h : b + a = c + a) : b = c :=
  add_cancel_l a b c ((Nat.add_comm a b).trans (h.trans (Nat.add_comm c a)))

/-- j < m cannot equal m (c + 1) + j'. -/
theorem big_ne (m c j j' : Nat) (hj : j < m) (h : j = m * (c + 1) + j') : False := by
  rw [Nat.mul_succ] at h
  have hm : m ≤ j := h ▸ Nat.le_trans (Nat.le_add_left m (m * c)) (Nat.le_add_right _ j')
  exact Nat.lt_irrefl j (Nat.lt_of_lt_of_le hj hm)

/-- **Base-m digits are unique.** -/
theorem digit_uniq (m : Nat) : ∀ (c c' j j' : Nat), j < m → j' < m → m * c + j = m * c' + j' → c = c' ∧ j = j'
  | 0, 0, j, j', _, _, h => by
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at h
    exact ⟨rfl, h⟩
  | 0, c' + 1, j, j', hj, _, h => by
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact (big_ne m c' j j' hj h).elim
  | c + 1, 0, j, j', _, hj', h => by
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact (big_ne m c j' j hj' h.symm).elim
  | c + 1, c' + 1, j, j', hj, hj', h => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.add_right_comm (m * c) m j, Nat.add_right_comm (m * c') m j'] at h
    have ih := digit_uniq m c c' j j' hj hj' (add_cancel_r m _ _ h)
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

/-- **The lifting of corners is injective.** -/
theorem lift_inj (m : Nat) : ∀ (c c' js js' : List Nat), c.length = js.length → c'.length = js'.length →
    c.length = c'.length → (∀ x, x ∈ js → x < m) → (∀ x, x ∈ js' → x < m) →
    liftC m c js = liftC m c' js' → c = c' ∧ js = js'
  | [], [], [], [], _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | [], [], _ :: _, _, h1, _, _, _, _, _ => Nat.noConfusion h1
  | [], [], [], _ :: _, _, h2, _, _, _, _ => Nat.noConfusion h2
  | [], _ :: _, _, _, _, _, h3, _, _, _ => Nat.noConfusion h3
  | _ :: _, [], _, _, _, _, h3, _, _, _ => Nat.noConfusion h3
  | _ :: _, _ :: _, [], _, h1, _, _, _, _, _ => Nat.noConfusion h1
  | _ :: _, _ :: _, _ :: _, [], _, h2, _, _, _, _ => Nat.noConfusion h2
  | a :: c, a' :: c', j :: js, j' :: js', h1, h2, h3, hj, hj', h => by
    have hh : m * a + j = m * a' + j' := List.cons.inj h |>.1
    have ht : liftC m c js = liftC m c' js' := List.cons.inj h |>.2
    have d := digit_uniq m a a' j j' (hj j (List.Mem.head _)) (hj' j' (List.Mem.head _)) hh
    have ih := lift_inj m c c' js js' (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)
      (fun x hx => hj x (List.Mem.tail _ hx)) (fun x hx => hj' x (List.Mem.tail _ hx)) ht
    rw [d.1, d.2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

end CornerInj

#print axioms CornerInj.add_cancel_l
#print axioms CornerInj.add_cancel_r
#print axioms CornerInj.big_ne
#print axioms CornerInj.digit_uniq
#print axioms CornerInj.lift_inj
