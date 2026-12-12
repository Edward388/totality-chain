/-
  lib/ResCoprimeDemo.lean — T46 shared library: over Int the resultant need not be a unit, and then Bezout 1 can fail.
  For f = x² + 1, g = x − 2: Res = 5, u f + v g = 5 (lib/ResBezoutCf), but no a, b ∈ Int[x] give a f + b g = 1
  (evaluate at x = 2: 5 · a(2) = 1).
    ev_ceq        coefficientwise equal lists have the same value
    five_ne_one   5 A + 0 B ≠ 1 in Int (by cases, no omega)
    demo_no_bez   no a, b with a f + b g = 1 over Int
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResCoprime

namespace LibResCoprimeDemo
open DetChain LibRing LibSum LibSemi LibPoly LibSylvRes LibResCoprime

variable {R : Type} (K : CRing R)

theorem ev_ceq (p q : List R) (h : CEq K p q) (x : R) : ev K p x = ev K q x := by
  rw [← sum_cf K x p (p.length + q.length) (Nat.le_add_right _ _), ← sum_cf K x q (p.length + q.length) (Nat.le_add_left _ _)]
  exact sum_ext (toSemi K) _ _ (fun k => by show K.mul (cf K p k) _ = K.mul (cf K q k) _; rw [h k]) _

theorem nat_five (k : Nat) : (k + 1) * 5 ≠ 1 := fun h => by
  have h' := Nat.succ.inj h
  cases k with
  | zero => exact Nat.noConfusion h'
  | succ j => exact Nat.noConfusion h'

theorem five_ne_one (B : Int) : ∀ A : Int, LibInt.intR.add (LibInt.intR.mul A 5) (LibInt.intR.mul B 0) ≠ 1 := by
  cases B with
  | ofNat n =>
    intro A
    cases A with
    | ofNat k =>
      cases k with
      | zero => exact fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')
      | succ k => exact fun h => Int.noConfusion h (fun h' => nat_five k h')
    | negSucc k => exact fun h => Int.noConfusion h
  | negSucc n =>
    intro A
    cases A with
    | ofNat k =>
      cases k with
      | zero => exact fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')
      | succ k => exact fun h => Int.noConfusion h (fun h' => nat_five k h')
    | negSucc k => exact fun h => Int.noConfusion h

theorem demo_no_bez : ¬ ∃ a b : List Int,
    CEq LibInt.intR (addP LibInt.intR (mulP LibInt.intR a [1, 0, 1]) (mulP LibInt.intR b [-2, 1])) [1] := by
  intro ⟨a, b, h⟩
  have e := ev_ceq LibInt.intR _ _ h 2
  rw [ev_addP, ev_mulP, ev_mulP] at e
  have e5 : ev LibInt.intR [1, 0, 1] 2 = 5 := rfl
  have e0 : ev LibInt.intR [-2, 1] 2 = 0 := rfl
  have e1 : ev LibInt.intR [1] 2 = 1 := rfl
  rw [e5, e0, e1] at e
  exact five_ne_one (ev LibInt.intR b 2) (ev LibInt.intR a 2) e

theorem demo_res5 : LibDet.det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [1, 0, 1] [-2, 1]) = 5 := by rfl

end LibResCoprimeDemo

#print axioms LibResCoprimeDemo.ev_ceq
#print axioms LibResCoprimeDemo.nat_five
#print axioms LibResCoprimeDemo.five_ne_one
#print axioms LibResCoprimeDemo.demo_no_bez
#print axioms LibResCoprimeDemo.demo_res5
