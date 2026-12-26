/-
  lib/acc/AccF3Ap.lean — T46 shared library, P vs NP cell 5' (round 233, route (ii): Razborov–Smolensky over F_3):
  the approximation of a whole AF formula (window 5's found/Pnp815) whose MOD gates all have modulus 3 (ModP3). For a
  seed τ (a list of coefficient vectors in [0,3)^K), apA3 τ f replaces each OR by the F_3 approximation orR3 τ, each
  AND by its De Morgan dual, and keeps each MOD 3 gate exact (nz3 of the sum). badA3 τ y f marks the inputs y where
  some OR/AND gate fails (its children are right, OR of them is true, and every round of τ is zero); where no gate
  fails the approximation equals the formula (ap3_ok, with asgB y as the assignment).
    ModP3, ModP3L, apA3, apL3, gfail3, badA3, badL3, or3_right, sumV_vals, ap3_ok, apL3_ok
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Bad
import lib.acc.AccEwAF2

namespace LibAccF3Ap
open Found.Pnp815 LibAccF3Deg LibAccF3Gate LibAccEwOrT LibAccEwDegOps LibAccEwAF1 LibAccEwAF2

mutual
def ModP3 : AF → Prop
  | .var _ => True
  | .neg f => ModP3 f
  | .andG l => ModP3L l
  | .orG l => ModP3L l
  | .modG m l => m = 3 ∧ ModP3L l
def ModP3L : AFL → Prop
  | .nil => True
  | .cons f l => ModP3 f ∧ ModP3L l
end

mutual
def apA3 (τ : List (List Nat)) : AF → (List Bool → Bool)
  | .var i => projB i
  | .neg f => fun y => !(apA3 τ f y)
  | .andG l => fun y => !(orR3 τ (negV (vals (apL3 τ l) y)))
  | .orG l => fun y => orR3 τ (vals (apL3 τ l) y)
  | .modG _ l => fun y => nz3 (sumV (vals (apL3 τ l) y))
def apL3 (τ : List (List Nat)) : AFL → List (List Bool → Bool)
  | .nil => []
  | .cons f l => apA3 τ f :: apL3 τ l
end

/-- an OR gate fails: OR is true and every round is zero. -/
def gfail3 (τ : List (List Nat)) (v : List Bool) : Bool := LibAccEwParity.orL v && !(orR3 τ v)

mutual
def badA3 (τ : List (List Nat)) (y : List Bool) : AF → Bool
  | .var _ => false
  | .neg f => badA3 τ y f
  | .andG l => badL3 τ y l || gfail3 τ (negV (valsL (asgB y) l))
  | .orG l => badL3 τ y l || gfail3 τ (valsL (asgB y) l)
  | .modG _ l => badL3 τ y l
def badL3 (τ : List (List Nat)) (y : List Bool) : AFL → Bool
  | .nil => false
  | .cons f l => badA3 τ y f || badL3 τ y l
end

theorem or3_right (τ : List (List Nat)) (v : List Bool) (h : gfail3 τ v = false) :
    orR3 τ v = LibAccEwParity.orL v := by
  cases ho : LibAccEwParity.orL v with
  | false => exact orR3_sound v ho τ
  | true =>
    have h' : (LibAccEwParity.orL v && !(orR3 τ v)) = false := h
    rw [ho] at h'
    revert h'; cases orR3 τ v <;> intro h'
    · exact Bool.noConfusion h'
    · rfl

theorem sumV_vals (x : Nat → Bool) : ∀ l : AFL, sumV (valsL x l) = sumI x l
  | .nil => rfl
  | .cons f l => by
    show i3 (evA x f) + sumV (valsL x l) = i3 (evA x f) + sumI x l
    rw [sumV_vals x l]

mutual
/-- **The approximation is right where no gate fails.** -/
theorem ap3_ok (τ : List (List Nat)) (y : List Bool) : ∀ f : AF, ModP3 f → badA3 τ y f = false →
    apA3 τ f y = evA (asgB y) f
  | .var _, _, _ => rfl
  | .neg f, hm, hb => by
    show (!apA3 τ f y) = !evA (asgB y) f
    rw [ap3_ok τ y f hm hb]
  | .andG l, hm, hb => by
    have hb' : (badL3 τ y l || gfail3 τ (negV (valsL (asgB y) l))) = false := hb
    have hv := apL3_ok τ y l hm (or_false_l hb')
    show (!orR3 τ (negV (vals (apL3 τ l) y))) = allA (asgB y) l
    rw [hv, or3_right τ _ (or_false_r hb'), all_or]
  | .orG l, hm, hb => by
    have hb' : (badL3 τ y l || gfail3 τ (valsL (asgB y) l)) = false := hb
    have hv := apL3_ok τ y l hm (or_false_l hb')
    show orR3 τ (vals (apL3 τ l) y) = anyA (asgB y) l
    rw [hv, or3_right τ _ (or_false_r hb'), any_or]
  | .modG m l, ⟨hm3, hm⟩, hb => by
    subst hm3
    have hv := apL3_ok τ y l hm hb
    show nz3 (sumV (vals (apL3 τ l) y)) = evA (asgB y) (.modG 3 l)
    rw [hv, ev_mod3, sumV_vals]
theorem apL3_ok (τ : List (List Nat)) (y : List Bool) : ∀ l : AFL, ModP3L l → badL3 τ y l = false →
    vals (apL3 τ l) y = valsL (asgB y) l
  | .nil, _, _ => rfl
  | .cons f l, ⟨hf, hl⟩, hb => by
    show apA3 τ f y :: vals (apL3 τ l) y = evA (asgB y) f :: valsL (asgB y) l
    rw [ap3_ok τ y f hf (or_false_l hb), apL3_ok τ y l hl (or_false_r hb)]
end

end LibAccF3Ap

#print axioms LibAccF3Ap.or3_right
#print axioms LibAccF3Ap.sumV_vals
#print axioms LibAccF3Ap.ap3_ok
#print axioms LibAccF3Ap.apL3_ok
