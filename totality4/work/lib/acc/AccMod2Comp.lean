/-
  lib/acc/AccMod2Comp.lean — T46 shared library, P vs NP cell 5' (round 59b, wall W22): composition is not additive
  in ACC0. A MOD 2 gate over MOD 2 gates computes the same function as one MOD 2 gate over all their inputs
  (mod2_comp), so composing parities adds neither depth nor gates; only the leaf count multiplies, which is the
  block measure again (W4). KRW-type additivity of a composition measure fails for formulas with MOD gates.
    pb, cnt2_le, pb_cons   the parity bit of the residue counter mod 2
    pb_app                 parity of a concatenation is the exclusive or of the parities
    mod2_comp              evA x (MOD2[MOD2 l1, MOD2 l2]) = evA x (MOD2 (l1 ++ l2))
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp815

namespace LibAccMod2Comp
open Found.Pnp815

def appL : AFL → AFL → AFL
  | .nil, l2 => l2
  | .cons f l1, l2 => .cons f (appL l1 l2)

def pb : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem cnt2_le (x : Nat → Bool) : ∀ l : AFL, cntM x 2 l ≤ 1
  | .nil => Nat.zero_le 1
  | .cons f l => by
    show (match evA x f with | true => wrapM 2 (cntM x 2 l + 1) | false => cntM x 2 l) ≤ 1
    have ih := cnt2_le x l
    cases evA x f with
    | false => exact ih
    | true =>
      show wrapM 2 (cntM x 2 l + 1) ≤ 1
      cases h : cntM x 2 l with
      | zero => exact Nat.le_refl 1
      | succ c =>
        rw [h] at ih
        have hc : c = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ih)
        rw [hc]; exact Nat.zero_le 1

theorem pb_cons (x : Nat → Bool) (f : AF) (l : AFL) :
    pb (cntM x 2 (.cons f l)) = xorB (evA x f) (pb (cntM x 2 l)) := by
  show pb (match evA x f with | true => wrapM 2 (cntM x 2 l + 1) | false => cntM x 2 l) = xorB (evA x f) (pb (cntM x 2 l))
  have hle := cnt2_le x l
  cases evA x f with
  | false => rfl
  | true =>
    cases h : cntM x 2 l with
    | zero => rfl
    | succ c =>
      rw [h] at hle
      have hc : c = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
      rw [hc]; rfl

theorem xor_assoc : ∀ a b c : Bool, xorB a (xorB b c) = xorB (xorB a b) c
  | true, true, true => rfl
  | true, true, false => rfl
  | true, false, _ => rfl
  | false, _, _ => rfl

theorem pb_app (x : Nat → Bool) (l2 : AFL) : ∀ l1 : AFL,
    pb (cntM x 2 (appL l1 l2)) = xorB (pb (cntM x 2 l1)) (pb (cntM x 2 l2))
  | .nil => rfl
  | .cons f l1 => by
    show pb (cntM x 2 (.cons f (appL l1 l2))) = xorB (pb (cntM x 2 (.cons f l1))) (pb (cntM x 2 l2))
    rw [pb_cons, pb_cons, pb_app x l2 l1, xor_assoc]

theorem ev_mod2 (x : Nat → Bool) (l : AFL) : evA x (.modG 2 l) = pb (cntM x 2 l) := by
  show (match cntM x 2 l with | 0 => false | _ + 1 => true) = pb (cntM x 2 l)
  cases cntM x 2 l <;> rfl

/-- **W22: a parity of parities is one parity gate.** -/
theorem mod2_comp (x : Nat → Bool) (l1 l2 : AFL) :
    evA x (.modG 2 (.cons (.modG 2 l1) (.cons (.modG 2 l2) .nil))) = evA x (.modG 2 (appL l1 l2)) := by
  rw [ev_mod2_pair, ev_mod2, ev_mod2, ev_mod2, pb_app]

end LibAccMod2Comp

#print axioms LibAccMod2Comp.cnt2_le
#print axioms LibAccMod2Comp.pb_cons
#print axioms LibAccMod2Comp.xor_assoc
#print axioms LibAccMod2Comp.pb_app
#print axioms LibAccMod2Comp.ev_mod2
#print axioms LibAccMod2Comp.mod2_comp
