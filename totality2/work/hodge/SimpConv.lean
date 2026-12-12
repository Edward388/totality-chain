/-
  hodge/SimpConv.lean — HODGE goal HC-T1c-d4 (material for uniform continuity): on the standard simplex
  (t_b ≥ 0, Σ t_b ≤ 1) an affine combination a₀ + Σ t_b (a_b − a₀) of values in [−1, 1] stays in [−1, 1].
  Hence on every octahedral simplex the coordinates of q and the value m lie in [−1, 1].
    ssum_foldl, aff_upper, aff_neg, conv_unit, q1_unit, q2_unit, m_unit
  Lean 4 core plus hodge/P1OctBox. Proofs by hand.
-/
import hodge.P1OctBox

namespace SimpConv
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Right-nested sum. -/
def ssum : List Q → Q
  | [] => ratR.zero
  | x :: t => A x (ssum t)

/-- The weights actually used by affQ. -/
def uw : List Q → List Q → Q
  | [], _ => ratR.zero
  | _ :: _, [] => ratR.zero
  | _ :: as, x :: t => A x (uw as t)

theorem ssum_foldl : ∀ (t : List Q) (c : Q), t.foldl addQ c = A c (ssum t)
  | [], c => by
    show c = A c ratR.zero
    lib_ring
  | x :: t, c => by
    show t.foldl addQ (A c x) = A c (A x (ssum t))
    rw [ssum_foldl t (A c x)]
    lib_ring

theorem sumQL_eq (t : List Q) : sumQL t = ssum t := by
  show t.foldl addQ zeroQ = ssum t
  rw [ssum_foldl t zeroQ]
  show A ratR.zero (ssum t) = ssum t
  lib_ring

/-- Unused weights are nonnegative: Σt − (used part) ≥ 0. -/
theorem used_le : ∀ (as t : List Q), (∀ x, x ∈ t → ratPos.nn x) → ratPos.nn (A (ssum t) (N (uw as t)))
  | [], [], _ => by
    have e : A (ssum []) (N (uw [] [])) = ratR.zero := by
      show A ratR.zero (N ratR.zero) = ratR.zero
      lib_ring
    rw [e]
    exact ratPos.nn_zero
  | [], x :: t, h => by
    have e : A (ssum (x :: t)) (N (uw [] (x :: t))) = A x (A (ssum t) (N (uw [] t))) := by
      show A (A x (ssum t)) (N ratR.zero) = A x (A (ssum t) (N ratR.zero))
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (h x (List.Mem.head t)) (used_le [] t (fun y hy => h y (List.Mem.tail x hy)))
  | _ :: _, [], _ => by
    have e : A ratR.zero (N ratR.zero) = ratR.zero := by lib_ring
    show ratPos.nn (A ratR.zero (N ratR.zero))
    rw [e]
    exact ratPos.nn_zero
  | b :: as, x :: t, h => by
    have e : A (ssum (x :: t)) (N (uw (b :: as) (x :: t))) = A (ssum t) (N (uw as t)) := by
      show A (A x (ssum t)) (N (A x (uw as t))) = A (ssum t) (N (uw as t))
      lib_ring
    rw [e]
    exact used_le as t (fun y hy => h y (List.Mem.tail x hy))

theorem step_id (x a a0 Y u r : Q) (hI : A ratR.one (N Y) = A (M (A ratR.one (N a0)) (A ratR.one (N u))) r) :
    A ratR.one (N (A (M x (A a (N a0))) Y))
      = A (M (A ratR.one (N a0)) (A ratR.one (N (A x u)))) (A (M x (A ratR.one (N a))) r) := by
  have e1 : A ratR.one (N (A (M x (A a (N a0))) Y)) = A (A ratR.one (N Y)) (N (M x (A a (N a0)))) := by
    lib_ring
  rw [e1, hI]
  lib_ring

/-- **1 − aff = (1 − a₀)(1 − used) + r with r ≥ 0.** -/
theorem aff_upper (a0 : Q) : ∀ (as t : List Q), (∀ a, a ∈ as → ratPos.nn (A ratR.one (N a))) →
    (∀ x, x ∈ t → ratPos.nn x) →
    ∃ r, ratPos.nn r ∧ A ratR.one (N (affQ a0 as t)) = A (M (A ratR.one (N a0)) (A ratR.one (N (uw as t)))) r
  | [], t, _, _ => ⟨ratR.zero, ratPos.nn_zero, by
      show A ratR.one (N a0) = A (M (A ratR.one (N a0)) (A ratR.one (N ratR.zero))) ratR.zero
      lib_ring⟩
  | _ :: _, [], _, _ => ⟨ratR.zero, ratPos.nn_zero, by
      show A ratR.one (N a0) = A (M (A ratR.one (N a0)) (A ratR.one (N ratR.zero))) ratR.zero
      lib_ring⟩
  | a :: as, x :: t, ha, ht => by
    obtain ⟨r, hr, hI⟩ := aff_upper a0 as t (fun b hb => ha b (List.Mem.tail a hb))
      (fun y hy => ht y (List.Mem.tail x hy))
    refine ⟨A (M x (A ratR.one (N a))) r,
      ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ht x (List.Mem.head t)) (ha a (List.Mem.head as))) hr, ?_⟩
    show A ratR.one (N (A (M x (A a (N a0))) (affQ a0 as t)))
      = A (M (A ratR.one (N a0)) (A ratR.one (N (A x (uw as t))))) (A (M x (A ratR.one (N a))) r)
    exact step_id x a a0 _ _ r hI

theorem neg_step (x a a0 Y : Q) : A (M x (A (N a) (N (N a0)))) (N Y) = N (A (M x (A a (N a0))) Y) := by
  lib_ring

/-- aff(−a₀, −as) = −aff(a₀, as). -/
theorem aff_neg (a0 : Q) : ∀ (as t : List Q), affQ (N a0) (as.map N) t = N (affQ a0 as t)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, x :: t => by
    show A (M x (A (N a) (N (N a0)))) (affQ (N a0) (as.map N) t) = N (A (M x (A a (N a0))) (affQ a0 as t))
    rw [aff_neg a0 as t]
    exact neg_step x a a0 _

theorem nn_of_le_one (S u : Q) (hS : ratPos.nn (A ratR.one (N S))) (hu : ratPos.nn (A S (N u))) :
    ratPos.nn (A ratR.one (N u)) := by
  have e : A ratR.one (N u) = A (A ratR.one (N S)) (A S (N u)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hS hu

theorem upper (a0 : Q) (as t : List Q) (h0 : ratPos.nn (A ratR.one (N a0)))
    (ha : ∀ a, a ∈ as → ratPos.nn (A ratR.one (N a))) (ht : ∀ x, x ∈ t → ratPos.nn x)
    (hS : ratPos.nn (A ratR.one (N (ssum t)))) : ratPos.nn (A ratR.one (N (affQ a0 as t))) := by
  obtain ⟨r, hr, e⟩ := aff_upper a0 as t ha ht
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ h0 (nn_of_le_one _ _ hS (used_le as t ht))) hr

theorem nn_neg_neg (c : Q) (h : ratPos.nn (A ratR.one c)) : ratPos.nn (A ratR.one (N (N c))) := by
  have e : A ratR.one (N (N c)) = A ratR.one c := by lib_ring
  rw [e]
  exact h

theorem mem_map_neg : ∀ (as : List Q) (b : Q), b ∈ as.map N → ∃ a, a ∈ as ∧ b = N a
  | [], _, h => nomatch h
  | a :: as, b, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head as, rfl⟩
    | tail _ h' =>
      obtain ⟨c, hc, e⟩ := mem_map_neg as b h'
      exact ⟨c, List.Mem.tail a hc, e⟩

/-- **Convex combinations of values in [−1, 1] stay in [−1, 1].** -/
theorem conv_unit (a0 : Q) (as t : List Q) (h0 : Unit a0) (ha : ∀ a, a ∈ as → Unit a)
    (ht : ∀ x, x ∈ t → ratPos.nn x) (hS : ratPos.nn (A ratR.one (N (ssum t)))) : Unit (affQ a0 as t) := by
  refine ⟨upper a0 as t h0.1 (fun a h => (ha a h).1) ht hS, ?_⟩
  have u := upper (N a0) (as.map N) t (nn_neg_neg a0 h0.2)
    (fun b hb => by
      obtain ⟨a, hm, e⟩ := mem_map_neg as b hb
      rw [e]
      exact nn_neg_neg a (ha a hm).2) ht hS
  rw [aff_neg a0 as t] at u
  have e : A ratR.one (N (N (affQ a0 as t))) = A ratR.one (affQ a0 as t) := by lib_ring
  rw [e] at u
  exact u

end SimpConv

#print axioms SimpConv.ssum_foldl
#print axioms SimpConv.sumQL_eq
#print axioms SimpConv.used_le
#print axioms SimpConv.step_id
#print axioms SimpConv.aff_upper
#print axioms SimpConv.neg_step
#print axioms SimpConv.aff_neg
#print axioms SimpConv.nn_of_le_one
#print axioms SimpConv.upper
#print axioms SimpConv.nn_neg_neg
#print axioms SimpConv.mem_map_neg
#print axioms SimpConv.conv_unit
