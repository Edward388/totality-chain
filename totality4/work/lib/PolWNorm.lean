/-
  lib/PolWNorm.lean — T46 shared library: the normal form of window 1's polynomial lists has monomials without
  trailing zeros and with pairwise different exponents (sixth part of path (a) of the open step L-WITTPOLY;
  lib/PolWEval, lib/PolWTrim).
    Diff s t           some exponent of s and t differs (a witness index)
    NotIn s f          every monomial of f differs from s
    NormP f            the monomials of f have no trailing zero and pairwise differ
    diff_of_monEq      monEq s t = false and no trailing zeros give a differing exponent
    normP_insertT, normP_normW, normP_addW      the normal form satisfies NormP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWTrim

namespace LibPolWNorm
open LibPolWEval LibPolWTrim

/-- some exponent differs. -/
def Diff (s t : List Nat) : Prop := ∃ j, expo s j ≠ expo t j

/-- every monomial of f differs from s. -/
def NotIn (s : MonW) : PolW → Prop
  | [] => True
  | u :: l => Diff u.1 s ∧ NotIn s l

/-- no trailing zeros and pairwise different monomials. -/
def NormP : PolW → Prop
  | [] => True
  | u :: l => NoTr u.1 ∧ NotIn u.1 l ∧ NormP l

theorem diff_symm {s t : List Nat} (h : Diff s t) : Diff t s :=
  match h with | ⟨j, hj⟩ => ⟨j, fun e => hj e.symm⟩

theorem beq_self' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self' n

theorem noTr_nonzero : ∀ (b : Nat) (l : List Nat), NoTr (b :: l) → ∃ j, expo (b :: l) j ≠ 0
  | _, [], h => ⟨0, h⟩
  | _, c :: l, h => match noTr_nonzero c l h with | ⟨j, hj⟩ => ⟨j + 1, hj⟩

/-- **Different lists without trailing zeros have a differing exponent.** -/
theorem diff_of_monEq : ∀ s t : List Nat, monEq s t = false → NoTr s → NoTr t → Diff s t
  | [], [], h, _, _ => Bool.noConfusion h
  | [], b :: t, _, _, ht => match noTr_nonzero b t ht with | ⟨j, hj⟩ => ⟨j, fun e => hj e.symm⟩
  | a :: s, [], _, hs, _ => match noTr_nonzero a s hs with | ⟨j, hj⟩ => ⟨j, hj⟩
  | a :: s, b :: t, h, hs, ht => by
    cases hab : (a == b) with
    | false => exact ⟨0, fun e => by
        have : (a == b) = true := by show Nat.beq a b = true; rw [show a = b from e]; exact beq_self' b
        rw [hab] at this; exact Bool.noConfusion this⟩
    | true =>
      have h2 : monEq s t = false := by
        have : monEq (a :: s) (b :: t) = monEq s t := by show (a == b && monEq s t) = _; rw [hab]; rfl
        rw [← this]; exact h
      match diff_of_monEq s t h2 (noTr_tail a s hs) (noTr_tail b t ht) with
      | ⟨j, hj⟩ => exact ⟨j + 1, hj⟩

theorem notIn_insertT (s : MonW) (t : MonW × Int) (hd : Diff t.1 s) : ∀ f : PolW, NotIn s f → NotIn s (insertT t f)
  | [], _ => by
    show NotIn s (if isZeroI t.2 = true then [] else [t])
    cases isZeroI t.2 with
    | true => exact trivial
    | false => exact ⟨hd, trivial⟩
  | u :: rest, h => by
    show NotIn s (if monEq u.1 t.1 = true then (if isZeroI (u.2 + t.2) = true then rest else (u.1, u.2 + t.2) :: rest)
      else u :: insertT t rest)
    cases monEq u.1 t.1 with
    | true =>
      show NotIn s (if isZeroI (u.2 + t.2) = true then rest else (u.1, u.2 + t.2) :: rest)
      cases isZeroI (u.2 + t.2) with
      | true => exact h.2
      | false => exact ⟨h.1, h.2⟩
    | false => exact ⟨h.1, notIn_insertT s t hd rest h.2⟩

/-- **insertT keeps the normal form.** -/
theorem normP_insertT (t : MonW × Int) (ht : NoTr t.1) : ∀ f : PolW, NormP f → NormP (insertT t f)
  | [], _ => by
    show NormP (if isZeroI t.2 = true then [] else [t])
    cases isZeroI t.2 with
    | true => exact trivial
    | false => exact ⟨ht, trivial, trivial⟩
  | u :: rest, h => by
    show NormP (if monEq u.1 t.1 = true then (if isZeroI (u.2 + t.2) = true then rest else (u.1, u.2 + t.2) :: rest)
      else u :: insertT t rest)
    cases hm : monEq u.1 t.1 with
    | true =>
      show NormP (if isZeroI (u.2 + t.2) = true then rest else (u.1, u.2 + t.2) :: rest)
      cases isZeroI (u.2 + t.2) with
      | true => exact h.2.2
      | false => exact ⟨h.1, h.2.1, h.2.2⟩
    | false =>
      exact ⟨h.1, notIn_insertT u.1 t (diff_symm (diff_of_monEq u.1 t.1 hm h.1 ht)) rest h.2.1,
        normP_insertT t ht rest h.2.2⟩

theorem normP_foldl : ∀ (p acc : PolW), NormP acc → NormP (p.foldl (fun acc t => insertT (trimM t.1, t.2) acc) acc)
  | [], _, h => h
  | t :: p, acc, h => normP_foldl p _ (normP_insertT (trimM t.1, t.2) (trimM_noTr t.1) acc h)

/-- **The normal form satisfies NormP.** -/
theorem normP_normW (p : PolW) : NormP (normW p) := normP_foldl p [] trivial

theorem normP_addW (p q : PolW) : NormP (addW p q) := normP_normW _

end LibPolWNorm

#print axioms LibPolWNorm.Diff
#print axioms LibPolWNorm.NotIn
#print axioms LibPolWNorm.NormP
#print axioms LibPolWNorm.diff_symm
#print axioms LibPolWNorm.noTr_nonzero
#print axioms LibPolWNorm.diff_of_monEq
#print axioms LibPolWNorm.notIn_insertT
#print axioms LibPolWNorm.normP_insertT
#print axioms LibPolWNorm.normP_foldl
#print axioms LibPolWNorm.normP_normW
#print axioms LibPolWNorm.normP_addW

#print axioms LibPolWNorm.beq_self'
