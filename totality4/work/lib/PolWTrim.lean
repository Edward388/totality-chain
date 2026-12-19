/-
  lib/PolWTrim.lean — T46 shared library: exponent lists up to trailing zeros (fourth part of path (a) of the open
  step L-WITTPOLY; lib/PolWEval).
    expo s j            the exponent s_j (0 past the end)
    NoTr s              s has no trailing zero
    trimM_expo          trimM keeps the exponents
    trimM_noTr          trimM leaves no trailing zero
    eq_of_expo          two lists without trailing zeros and with the same exponents are equal
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWEval

namespace LibPolWTrim
open LibPolWEval

/-- the exponent s_j (0 past the end). -/
def expo : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: s, j + 1 => expo s j

/-- no trailing zero. -/
def NoTr : List Nat → Prop
  | [] => True
  | [a] => a ≠ 0
  | _ :: b :: l => NoTr (b :: l)

theorem expo_app_zero : ∀ (s : List Nat) (j : Nat), expo (s ++ [0]) j = expo s j
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: s, j + 1 => expo_app_zero s j

theorem noTr_app : ∀ (l : List Nat) (a : Nat), a ≠ 0 → NoTr (l ++ [a])
  | [], _, h => h
  | [_], _, h => h
  | _ :: b :: l, a, h => noTr_app (b :: l) a h

theorem dropWhile_props : ∀ x : List Nat,
    (∀ j, expo (List.reverseAux (List.dropWhile (fun a => a == 0) x) []) j = expo (List.reverseAux x []) j) ∧
      NoTr (List.reverseAux (List.dropWhile (fun a => a == 0) x) [])
  | [] => ⟨fun _ => rfl, trivial⟩
  | a :: y => by
    have hr : List.reverseAux (a :: y) [] = List.reverseAux y [] ++ [a] := revAux_app y [] [a]
    cases h : (a == 0) with
    | true =>
      have e1 : List.dropWhile (fun a => a == 0) (a :: y) = List.dropWhile (fun a => a == 0) y := by
        show (match a == 0 with | true => List.dropWhile (fun a => a == 0) y | false => a :: y) = _; rw [h]
      rw [e1, hr, Nat.eq_of_beq_eq_true h]
      exact ⟨fun j => ((dropWhile_props y).1 j).trans (expo_app_zero _ j).symm, (dropWhile_props y).2⟩
    | false =>
      have e1 : List.dropWhile (fun a => a == 0) (a :: y) = a :: y := by
        show (match a == 0 with | true => List.dropWhile (fun a => a == 0) y | false => a :: y) = _; rw [h]
      rw [e1, hr]
      exact ⟨fun _ => rfl, noTr_app _ a (fun e => by rw [e] at h; exact Bool.noConfusion h)⟩

/-- **trimM keeps the exponents.** -/
theorem trimM_expo (m : MonW) (j : Nat) : expo (trimM m) j = expo m j := by
  show expo (List.reverseAux (List.dropWhile (fun a => a == 0) (List.reverseAux m [])) []) j = _
  rw [(dropWhile_props (List.reverseAux m [])).1 j]
  exact congrArg (fun l => expo l j) (rev_rev m)

/-- **trimM leaves no trailing zero.** -/
theorem trimM_noTr (m : MonW) : NoTr (trimM m) := (dropWhile_props (List.reverseAux m [])).2

theorem noTr_tail : ∀ (a : Nat) (s : List Nat), NoTr (a :: s) → NoTr s
  | _, [], _ => trivial
  | _, _ :: _, h => h

theorem nil_of_zero : ∀ s : List Nat, NoTr s → (∀ j, expo s j = 0) → s = []
  | [], _, _ => rfl
  | [a], h, hz => absurd (hz 0) h
  | a :: b :: l, h, hz => by
    have := nil_of_zero (b :: l) h (fun j => hz (j + 1))
    exact nomatch this

/-- **Lists without trailing zeros and with the same exponents are equal.** -/
theorem eq_of_expo : ∀ s t : List Nat, NoTr s → NoTr t → (∀ j, expo s j = expo t j) → s = t
  | [], t, _, ht, h => (nil_of_zero t ht (fun j => (h j).symm)).symm
  | a :: s, [], hs, _, h => nil_of_zero (a :: s) hs h
  | a :: s, b :: t, hs, ht, h => by
    have hab : a = b := h 0
    rw [hab, eq_of_expo s t (noTr_tail a s hs) (noTr_tail b t ht) (fun j => h (j + 1))]

end LibPolWTrim

#print axioms LibPolWTrim.expo
#print axioms LibPolWTrim.NoTr
#print axioms LibPolWTrim.expo_app_zero
#print axioms LibPolWTrim.noTr_app
#print axioms LibPolWTrim.dropWhile_props
#print axioms LibPolWTrim.trimM_expo
#print axioms LibPolWTrim.trimM_noTr
#print axioms LibPolWTrim.noTr_tail
#print axioms LibPolWTrim.nil_of_zero
#print axioms LibPolWTrim.eq_of_expo
