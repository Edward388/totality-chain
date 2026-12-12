/-
  hodge/SimpUnit.lean — HODGE goal HC-T1c-d4 (bounds on the simplex): for every octahedral simplex s and every
  point t of the standard simplex, the two coordinates of q = qOf s t and the value m = mOf s t lie in [−1, 1].
    nn_of_nnq, one_sub_sum, map_unit, affG_fst, affG_snd, m_unit, q1_unit, q2_unit
  Lean 4 core plus hodge/SimpConv. Proofs by hand.
-/
import hodge.SimpConv

namespace SimpUnit
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox SimpConv

local notation "A" => ratR.add
local notation "N" => ratR.neg

theorem sub_zero' (x : Q) : subQ x zeroQ = x := by
  show A x (N ratR.zero) = x
  lib_ring

theorem nn_of_nnq (x : Q) (h : NNQ x) : ratPos.nn x := by
  have t := QLe.nn_sub_of_le h
  rw [sub_zero'] at t
  exact t

theorem one_sub_sum (t : List Q) (h : leQ (sumQL t) oneQ) : ratPos.nn (A ratR.one (N (ssum t))) := by
  have u := QLe.nn_sub_of_le h
  rw [sumQL_eq] at u
  exact u

theorem map_unit (f : Nat → Q) (hf : ∀ v, Unit (f v)) : ∀ (l : List Nat) (a : Q), a ∈ l.map f → Unit a
  | [], _, h => nomatch h
  | v :: l, a, h => by
    cases h with
    | head => exact hf v
    | tail _ h' => exact map_unit f hf l a h'

theorem affG_fst (a0 : GQ) : ∀ (as : List GQ) (t : List Q), (affG a0 as t).1 = affQ a0.1 (as.map Prod.fst) t
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, x :: t => by
    show addQ (mulQ x (addQ a.1 (negQ a0.1))) (affG a0 as t).1
      = addQ (mulQ x (subQ a.1 a0.1)) (affQ a0.1 (as.map Prod.fst) t)
    rw [affG_fst a0 as t]
    rfl

theorem affG_snd (a0 : GQ) : ∀ (as : List GQ) (t : List Q), (affG a0 as t).2 = affQ a0.2 (as.map Prod.snd) t
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, x :: t => by
    show addQ (mulQ x (addQ a.2 (negQ a0.2))) (affG a0 as t).2
      = addQ (mulQ x (subQ a.2 a0.2)) (affQ a0.2 (as.map Prod.snd) t)
    rw [affG_snd a0 as t]
    rfl

theorem map_fst : ∀ l : List Nat, (l.map qv).map Prod.fst = l.map (fun v => (qv v).1)
  | [] => rfl
  | v :: l => by
    show (qv v).1 :: (l.map qv).map Prod.fst = (qv v).1 :: l.map (fun v => (qv v).1)
    rw [map_fst l]

theorem map_snd : ∀ l : List Nat, (l.map qv).map Prod.snd = l.map (fun v => (qv v).2)
  | [] => rfl
  | v :: l => by
    show (qv v).2 :: (l.map qv).map Prod.snd = (qv v).2 :: l.map (fun v => (qv v).2)
    rw [map_snd l]

section
variable (s : Simp) (t : List Q) (d : Nat) (ht : InSimplex d t)

include ht in
/-- **m ∈ [−1, 1] on the simplex.** -/
theorem m_unit : Unit (mOf s t) :=
  conv_unit _ _ t (unit (nthD s 0 0)).2.2 (map_unit mv (fun v => (unit v).2.2) _)
    (fun x hx => nn_of_nnq x (ht.2.1 x hx)) (one_sub_sum t ht.2.2)

include ht in
theorem q1_unit : Unit (qOf s t).1 := by
  show Unit (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) t).1
  rw [affG_fst, map_fst]
  exact conv_unit _ _ t (unit (nthD s 0 0)).1 (map_unit (fun v => (qv v).1) (fun v => (unit v).1) _)
    (fun x hx => nn_of_nnq x (ht.2.1 x hx)) (one_sub_sum t ht.2.2)

include ht in
theorem q2_unit : Unit (qOf s t).2 := by
  show Unit (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) t).2
  rw [affG_snd, map_snd]
  exact conv_unit _ _ t (unit (nthD s 0 0)).2.1 (map_unit (fun v => (qv v).2) (fun v => (unit v).2.1) _)
    (fun x hx => nn_of_nnq x (ht.2.1 x hx)) (one_sub_sum t ht.2.2)

end

end SimpUnit

#print axioms SimpUnit.sub_zero'
#print axioms SimpUnit.nn_of_nnq
#print axioms SimpUnit.one_sub_sum
#print axioms SimpUnit.map_unit
#print axioms SimpUnit.affG_fst
#print axioms SimpUnit.affG_snd
#print axioms SimpUnit.map_fst
#print axioms SimpUnit.map_snd
#print axioms SimpUnit.m_unit
#print axioms SimpUnit.q1_unit
#print axioms SimpUnit.q2_unit
