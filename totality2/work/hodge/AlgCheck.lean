/-
  hodge/AlgCheck.lean — T41 goal G758a-3: a Boolean checker for the algebraicity predicate Alg of hodge/AlgPred, with
  its soundness proof, so that membership of explicit characters can be settled by rfl.
    sub         remove the entries of g from l (Option)
    sub_perm    sub g l = some r  ⇒  l ~ g ++ r
    chk         peel a complementary pair [x, m − x] off the head, or remove a generator, and recurse (fuel)
    chk_sound   chk m G f l = true  ⇒  Alg m G l
    ex_pairs    example: [1, 11, 5, 7] is in Alg for m = 12 with no generators (rfl + chk_sound)
  Lean 4 core plus hodge/AlgPerm, lib/BoolNat.
-/
import hodge.AlgPerm
import lib.BoolNat

namespace AlgCheck
open Indecomp PairsSplit AlgPred AlgPerm

theorem or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- remove the entries of g (with multiplicity) from l -/
def sub : List Nat → List Nat → Option (List Nat)
  | [], l => some l
  | x :: g, l =>
    match l.contains x with
    | true => sub g (l.erase x)
    | false => none

theorem sub_perm : ∀ (g l r : List Nat), sub g l = some r → List.Perm l (g ++ r)
  | [], l, r, h => by
    have e : l = r := Option.some.inj h
    rw [e]
    exact List.Perm.refl _
  | x :: g, l, r, h => by
    cases hc : l.contains x with
    | false =>
      have h' : (match l.contains x with | true => sub g (l.erase x) | false => none) = some r := h
      rw [hc] at h'
      have h'' : (none : Option (List Nat)) = some r := h'
      cases h''
    | true =>
      have h' : (match l.contains x with | true => sub g (l.erase x) | false => none) = some r := h
      rw [hc] at h'
      exact List.Perm.trans (perm_erase x l hc) (List.Perm.cons x (sub_perm g (l.erase x) r h'))

/-- try each generator of Gs: remove it from l and hand the rest to c -/
def tryG (c : List Nat → Bool) : List (List Nat) → List Nat → Bool
  | [], _ => false
  | g :: Gs, l =>
    (match sub g l with
     | some r => c r
     | none => false) || tryG c Gs l

/-- the checker: peel a complementary pair off the head, or a generator, and recurse -/
def chk (m : Nat) (G : List (List Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f + 1, x :: t =>
    ((Nat.ble x m && t.contains (m - x)) && chk m G f (t.erase (m - x))) || tryG (chk m G f) G (x :: t)

theorem tryG_sound (m : Nat) (G : List (List Nat)) (c : List Nat → Bool) (hc : ∀ r, c r = true → Alg m G r) :
    ∀ Gs : List (List Nat), (∀ g, g ∈ Gs → g ∈ G) → ∀ l, tryG c Gs l = true → Alg m G l
  | [], _, _, h => Bool.noConfusion h
  | g :: Gs, hG, l, h => by
    cases or_cases h with
    | inl h1 =>
      cases hs : sub g l with
      | none =>
        have h1' : (match sub g l with | some r => c r | none => false) = true := h1
        rw [hs] at h1'
        have h1'' : false = true := h1'
        exact Bool.noConfusion h1''
      | some r =>
        have h1' : (match sub g l with | some r => c r | none => false) = true := h1
        rw [hs] at h1'
        exact Alg.perm (List.Perm.symm (sub_perm g l r hs))
          (Alg.app (Alg.gen g (hG g (List.Mem.head Gs))) (hc r h1'))
    | inr h2 => exact tryG_sound m G c hc Gs (fun g' hg' => hG g' (List.Mem.tail g hg')) l h2

/-- **Soundness of the checker.** -/
theorem chk_sound (m : Nat) (G : List (List Nat)) : ∀ (f : Nat) (l : List Nat), chk m G f l = true → Alg m G l
  | _, [], _ => Alg.nil
  | 0, _ :: _, h => Bool.noConfusion h
  | f + 1, x :: t, h => by
    cases or_cases h with
    | inl h1 =>
      have hle : x ≤ m := LibBoolNat.ble_le (and_l (and_l h1))
      have hc : t.contains (m - x) = true := and_r (and_l h1)
      have hr := chk_sound m G f (t.erase (m - x)) (and_r h1)
      have hxy : x + (m - x) = m := MailletSplit.add_sub_of_le' x m hle
      exact Alg.perm (List.Perm.cons x (List.Perm.symm (perm_erase (m - x) t hc)))
        (Alg.app (Alg.pair x (m - x) hxy) hr)
    | inr h2 => exact tryG_sound m G (chk m G f) (fun r hr => chk_sound m G f r hr) G (fun g hg => hg) (x :: t) h2

theorem ex_pairs : Alg 12 [] [1, 11, 5, 7] := chk_sound 12 [] 4 [1, 11, 5, 7] rfl

end AlgCheck

#print axioms AlgCheck.or_cases
#print axioms AlgCheck.and_l
#print axioms AlgCheck.and_r
#print axioms AlgCheck.sub_perm
#print axioms AlgCheck.tryG_sound
#print axioms AlgCheck.chk_sound
#print axioms AlgCheck.ex_pairs
