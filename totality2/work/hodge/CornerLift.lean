/-
  hodge/CornerLift.lean — HODGE goal HC-T3d-1 (grouping the corners of the lattice k m by the corners of the
  lattice k): for a corner c of corners d k (stmt/hodgef/Simplex) and offsets j of length d with every entry < m,
  the list m c + j (entrywise) is a corner of corners d (k m). So the m^d subcubes of side 1/(k m) of a cube of
  side 1/k inside the simplex are again inside it; the remaining corners of the finer lattice form the boundary
  band (next step).
    liftC      the entrywise m c + j
    len_lift   its length
    swap4      a + b + (c + d) = a + c + (b + d)
    sum_lift   sumN (m c + j) = m sumN c + sumN j
    sum_lt     entries < m: sumN j + length j <= m length j
    mul_le_l   k a <= k b from a <= b
    lift_mem   the statement
  Lean 4 core plus hodge/CornerMem. Proofs by hand.
-/
import hodge.CornerMem

namespace CornerLift
open Open.HodgeF CornerMem

/-- The entrywise m c + j. -/
def liftC (m : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | c :: cs, j :: js => (m * c + j) :: liftC m cs js

theorem len_lift (m : Nat) : ∀ (cs js : List Nat), cs.length = js.length → (liftC m cs js).length = cs.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: cs, _ :: js, h => congrArg Nat.succ (len_lift m cs js (Nat.succ.inj h))

theorem swap4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc a c]

theorem sum_lift (m : Nat) : ∀ (cs js : List Nat), cs.length = js.length →
    sumN (liftC m cs js) = m * sumN cs + sumN js
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | c :: cs, j :: js, h => by
    show sumN ((m * c + j) :: liftC m cs js) = m * sumN (c :: cs) + sumN (j :: js)
    rw [sumN_cons, sumN_cons, sumN_cons, sum_lift m cs js (Nat.succ.inj h), Nat.left_distrib]
    exact swap4 (m * c) j (m * sumN cs) (sumN js)

theorem sum_lt (m : Nat) : ∀ js : List Nat, (∀ x, x ∈ js → x < m) → sumN js + js.length ≤ m * js.length
  | [], _ => Nat.le_refl 0
  | j :: js, h => by
    rw [sumN_cons]
    show j + sumN js + (js.length + 1) ≤ m * (js.length + 1)
    rw [Nat.mul_succ]
    have ih := sum_lt m js (fun x hx => h x (List.Mem.tail _ hx))
    have hj : j + 1 ≤ m := h j (List.Mem.head _)
    have e : j + sumN js + (js.length + 1) = sumN js + js.length + (j + 1) := by
      rw [Nat.add_comm j (sumN js), swap4 (sumN js) j js.length 1]
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_right ih (j + 1)) (Nat.add_le_add_left hj _)

theorem mul_le_l : ∀ (k a b : Nat), a ≤ b → k * a ≤ k * b
  | 0, a, b, _ => Nat.le_of_eq ((Nat.zero_mul a).trans (Nat.zero_mul b).symm)
  | k + 1, a, b, h => by
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right (mul_le_l k a b h) a) (Nat.add_le_add_left h _)

/-- **The subcorners of a corner of the lattice k are corners of the lattice k m.** -/
theorem lift_mem (d k m : Nat) (c js : List Nat) (hc : c ∈ corners d k) (hl : js.length = d)
    (hj : ∀ x, x ∈ js → x < m) : liftC m c js ∈ corners d (k * m) := by
  obtain ⟨hcl, hcs⟩ := corners_mem d k c hc
  have hl' : c.length = js.length := hcl.trans hl.symm
  apply corners_of d (k * m) _ ((len_lift m c js hl').trans hcl)
  rw [sum_lift m c js hl']
  have h1 := sum_lt m js hj
  rw [hl] at h1
  have h2 : m * (sumN c + d) ≤ m * k := mul_le_l m _ _ hcs
  rw [Nat.left_distrib] at h2
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _))
    (Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans h2 (Nat.le_of_eq (Nat.mul_comm m k))))

end CornerLift

#print axioms CornerLift.len_lift
#print axioms CornerLift.swap4
#print axioms CornerLift.sum_lift
#print axioms CornerLift.sum_lt
#print axioms CornerLift.mul_le_l
#print axioms CornerLift.lift_mem
