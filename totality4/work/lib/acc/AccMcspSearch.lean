/-
  lib/acc/AccMcspSearch.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): the search version of the MCSP of
  AccMcsp and MCSP as a language on truth-table bits (the form (Nat → Bool) → Bool used by AccMagMMW.mag_skel).
    findB, find_some, find_none     the first list element passing a Boolean test
    searchB, search_some, search_none
                                    searchB n s T returns a formula of size ≤ s over n variables computing T on every
                                    n-bit input, or none when there is no such formula
    idxB, ttOf, LmcspB, lmcsp_true  the truth table of x : Nat → Bool on n-bit inputs (input a read at its binary value)
                                    and MCSP[s] as a language: LmcspB n s x = mcspB n s (ttOf x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcsp

namespace LibAccMcspSearch
open LibAccMcsp

/-- the first element passing p. -/
def findB {A : Type} (p : A → Bool) : List A → Option A
  | [] => none
  | a :: l => match p a with
    | true => some a
    | false => findB p l

theorem find_some {A : Type} (p : A → Bool) : ∀ (l : List A) (a : A), findB p l = some a → Mem a l ∧ p a = true
  | [], _, h => nomatch h
  | b :: l, a, h => by
    have h0 : (match p b with | true => some b | false => findB p l) = some a := h
    cases hb : p b with
    | true =>
      rw [hb] at h0
      have e : b = a := Option.some.inj h0
      subst e
      exact ⟨Or.inl rfl, hb⟩
    | false =>
      rw [hb] at h0
      exact match find_some p l a h0 with | ⟨m, z⟩ => ⟨Or.inr m, z⟩

theorem find_none {A : Type} (p : A → Bool) : ∀ (l : List A), findB p l = none → ∀ a, Mem a l → p a = false
  | [], _, _, h => nomatch h
  | b :: l, h, a, hm => by
    have h0 : (match p b with | true => some b | false => findB p l) = none := h
    cases hb : p b with
    | true => rw [hb] at h0; exact nomatch h0
    | false =>
      rw [hb] at h0
      exact match hm with
      | Or.inl e => by subst e; exact hb
      | Or.inr hm' => find_none p l h0 a hm'

/-- the agreement test of a formula with a truth table. -/
def agreeB (n : Nat) (T : List Bool → Bool) (f : BF) : Bool := allL (fun a => eqB (evB a f) (T a)) (bitsL n)

/-- **search-MCSP.** -/
def searchB (n s : Nat) (T : List Bool → Bool) : Option BF := findB (agreeB n T) (formsB n s)

theorem search_some (n s : Nat) (T : List Bool → Bool) (f : BF) (h : searchB n s T = some f) :
    szB f ≤ s ∧ VarsB n f ∧ ∀ a, Mem a (bitsL n) → evB a f = T a :=
  match find_some _ _ f h with
  | ⟨hm, ha⟩ => match (forms_iff n s f).1 hm with
    | ⟨hs, hv⟩ => ⟨hs, hv, fun a hma => eqB_iff _ _ (all_true _ _ ha a hma)⟩

theorem false_ne_true' : false ≠ true := fun h => Bool.noConfusion h

theorem search_none (n s : Nat) (T : List Bool → Bool) (h : searchB n s T = none) :
    ¬ ∃ f, szB f ≤ s ∧ VarsB n f ∧ ∀ a, Mem a (bitsL n) → evB a f = T a :=
  fun ⟨f, hs, hv, hT⟩ =>
    have h1 : agreeB n T f = true := all_of _ _ (fun a ha => by rw [hT a ha]; exact eqB_refl _)
    have h2 : agreeB n T f = false := find_none _ _ h f ((forms_iff n s f).2 ⟨hs, hv⟩)
    false_ne_true' (h2.symm.trans h1)

/-- the binary value of a bit list (first bit lowest). -/
def idxB : List Bool → Nat
  | [] => 0
  | false :: a => 2 * idxB a
  | true :: a => 2 * idxB a + 1

/-- the truth table of x on n-bit inputs. -/
def ttOf (x : Nat → Bool) (a : List Bool) : Bool := x (idxB a)

/-- **MCSP[s] as a language** on truth-table bits x 0 … x (2^n − 1). -/
def LmcspB (n s : Nat) (x : Nat → Bool) : Bool := mcspB n s (ttOf x)

theorem lmcsp_true (n s : Nat) (x : Nat → Bool) :
    LmcspB n s x = true ↔ ∃ f, szB f ≤ s ∧ VarsB n f ∧ ∀ a, Mem a (bitsL n) → evB a f = x (idxB a) :=
  mcsp_true n s (ttOf x)

end LibAccMcspSearch

#print axioms LibAccMcspSearch.find_some
#print axioms LibAccMcspSearch.find_none
#print axioms LibAccMcspSearch.search_some
#print axioms LibAccMcspSearch.false_ne_true'
#print axioms LibAccMcspSearch.search_none
#print axioms LibAccMcspSearch.lmcsp_true
