/-
  lib/acc/AccMcspAnti.lean — T46 shared library, P vs NP cell 5' (S5, GoodW; work/PNP_MAG.md 2026-12-20 14:55): anti-checkers
  for MCSP. A list Y of inputs refutes a formula f against a truth table T when f and T differ somewhere on Y; Y is an
  anti-checker for (n, s, T) when it refutes every formula of formsB n s. An anti-checker of n-bit inputs certifies that T
  has no formula of size ≤ s (anti_sound), and every no-instance has one with at most |formsB n s| points, one disagreement
  per formula (anti_exists). So ¬MCSP[s](T) is an OR, over candidate point sets Y, of a test reading only T on Y — the shape
  of the local (oracle fan-in |Y|·n) upper bounds behind the locality barrier; the size of the smallest anti-checker is the
  parameter that decides whether such a bound is local (small_anti, open, PNP_MAG).
    neqP, refutes, antiB
    refutes_cons, refutes_head, agree_false, mcsp_false_forms
    pickL, len_pick, pick_bits, pick_ref
    anti_sound, anti_exists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspSearch

namespace LibAccMcspAnti
open LibAccMcsp LibAccMcspSearch

def neqP (T : List Bool → Bool) (f : BF) (a : List Bool) : Bool := !eqB (evB a f) (T a)

def refutes (T : List Bool → Bool) (Y : List (List Bool)) (f : BF) : Bool := anyL (neqP T f) Y

def antiB (n s : Nat) (T : List Bool → Bool) (Y : List (List Bool)) : Bool := allL (refutes T Y) (formsB n s)

theorem refutes_cons (T : List Bool → Bool) (Y : List (List Bool)) (b : List Bool) (f : BF)
    (h : refutes T Y f = true) : refutes T (b :: Y) f = true := by
  show (neqP T f b || anyL (neqP T f) Y) = true
  have h' : anyL (neqP T f) Y = true := h
  rw [h']; cases neqP T f b <;> rfl

theorem refutes_head (T : List Bool → Bool) (Y : List (List Bool)) (b : List Bool) (f : BF)
    (h : neqP T f b = true) : refutes T (b :: Y) f = true := by
  show (neqP T f b || anyL (neqP T f) Y) = true
  rw [h]; rfl

theorem neq_of_ne (T : List Bool → Bool) (f : BF) (a : List Bool) (h : neqP T f a = false) : evB a f = T a := by
  have h' : (!eqB (evB a f) (T a)) = false := h
  cases he : eqB (evB a f) (T a) with
  | true => exact eqB_iff _ _ he
  | false => rw [he] at h'; exact nomatch h'

/-- **A formula that disagrees with T somewhere has a disagreement point found by search.** -/
theorem agree_false (n : Nat) (T : List Bool → Bool) (f : BF) (h : agreeB n T f = false) :
    ∃ a, findB (neqP T f) (bitsL n) = some a := by
  cases hf : findB (neqP T f) (bitsL n) with
  | some a => exact ⟨a, rfl⟩
  | none =>
    have hall : agreeB n T f = true := all_of _ (bitsL n) (fun a hm => by
      have e := neq_of_ne T f a (find_none _ _ hf a hm)
      show eqB (evB a f) (T a) = true
      rw [e]; exact eqB_refl _)
    rw [hall] at h; exact nomatch h

theorem mcsp_false_forms (n s : Nat) (T : List Bool → Bool) (h : mcspB n s T = false) :
    ∀ f, Mem f (formsB n s) → agreeB n T f = false := fun f hm => by
  cases ha : agreeB n T f with
  | false => rfl
  | true =>
    have : mcspB n s T = true := any_of (agreeB n T) f ha (formsB n s) hm
    rw [this] at h; exact nomatch h

def optC {A : Type} : Option A → List A → List A
  | none, l => l
  | some a, l => a :: l

/-- one disagreement point per formula. -/
def pickL (n : Nat) (T : List Bool → Bool) : List BF → List (List Bool)
  | [] => []
  | f :: fs => optC (findB (neqP T f) (bitsL n)) (pickL n T fs)

def lenX {A : Type} : List A → Nat
  | [] => 0
  | _ :: l => lenX l + 1

theorem len_opt {A : Type} (l : List A) : ∀ o : Option A, lenX (optC o l) ≤ lenX l + 1
  | none => Nat.le_succ _
  | some _ => Nat.le_refl _

theorem len_pick (n : Nat) (T : List Bool → Bool) : ∀ fs, lenX (pickL n T fs) ≤ lenX fs
  | [] => Nat.le_refl 0
  | _ :: fs => Nat.le_trans (len_opt _ _) (Nat.succ_le_succ (len_pick n T fs))

theorem mem_opt {A : Type} (x : A) (l : List A) : ∀ o : Option A, Mem x (optC o l) → Mem x l ∨ o = some x
  | none, h => Or.inl h
  | some _, h => match h with
    | Or.inl e => Or.inr (congrArg some e.symm)
    | Or.inr m => Or.inl m

theorem pick_bits (n : Nat) (T : List Bool → Bool) : ∀ fs a, Mem a (pickL n T fs) → Mem a (bitsL n)
  | [], _, h => nomatch h
  | _ :: fs, a, h => match mem_opt a _ _ h with
    | Or.inl m => pick_bits n T fs a m
    | Or.inr e => (find_some _ _ a e).1

theorem refutes_opt (T : List Bool → Bool) (f : BF) (l : List (List Bool)) :
    ∀ o, refutes T l f = true → refutes T (optC o l) f = true
  | none, h => h
  | some b, h => refutes_cons T l b f h

theorem pick_ref (n : Nat) (T : List Bool → Bool) : ∀ fs, (∀ f, Mem f fs → agreeB n T f = false) →
    ∀ f, Mem f fs → refutes T (pickL n T fs) f = true
  | [], _, _, h => nomatch h
  | g :: fs, hall, f, hm => by
    show refutes T (optC (findB (neqP T g) (bitsL n)) (pickL n T fs)) f = true
    match hm with
    | Or.inl e =>
      subst e
      match agree_false n T f (hall f (Or.inl rfl)) with
      | ⟨a, ha⟩ => rw [ha]; exact refutes_head T _ a f (find_some _ _ a ha).2
    | Or.inr m =>
      exact refutes_opt T f _ _ (pick_ref n T fs (fun h hh => hall h (Or.inr hh)) f m)

/-- **An anti-checker of n-bit inputs certifies a no-instance.** -/
theorem anti_sound (n s : Nat) (T : List Bool → Bool) (Y : List (List Bool)) (hY : ∀ a, Mem a Y → Mem a (bitsL n))
    (h : antiB n s T Y = true) : mcspB n s T = false := by
  cases hm : mcspB n s T with
  | false => rfl
  | true =>
    have hm' : anyL (agreeB n T) (formsB n s) = true := hm
    match any_true _ _ hm' with
    | ⟨f, hf, ha⟩ =>
      have hr : anyL (neqP T f) Y = true := all_true _ _ h f hf
      match any_true _ _ hr with
      | ⟨a, hya, hn⟩ =>
        have e : evB a f = T a := eqB_iff _ _ (all_true _ _ ha a (hY a hya))
        have hn' : (!eqB (evB a f) (T a)) = true := hn
        rw [e, eqB_refl] at hn'; exact nomatch hn'

/-- **Every no-instance has an anti-checker with at most |formsB n s| points.** -/
theorem anti_exists (n s : Nat) (T : List Bool → Bool) (h : mcspB n s T = false) :
    ∃ Y, lenX Y ≤ lenX (formsB n s) ∧ (∀ a, Mem a Y → Mem a (bitsL n)) ∧ antiB n s T Y = true :=
  ⟨pickL n T (formsB n s), len_pick n T _, pick_bits n T _,
   all_of _ _ (pick_ref n T _ (mcsp_false_forms n s T h))⟩

end LibAccMcspAnti

#print axioms LibAccMcspAnti.refutes_cons
#print axioms LibAccMcspAnti.refutes_head
#print axioms LibAccMcspAnti.neq_of_ne
#print axioms LibAccMcspAnti.agree_false
#print axioms LibAccMcspAnti.mcsp_false_forms
#print axioms LibAccMcspAnti.len_opt
#print axioms LibAccMcspAnti.len_pick
#print axioms LibAccMcspAnti.mem_opt
#print axioms LibAccMcspAnti.pick_bits
#print axioms LibAccMcspAnti.refutes_opt
#print axioms LibAccMcspAnti.pick_ref
#print axioms LibAccMcspAnti.anti_sound
#print axioms LibAccMcspAnti.anti_exists
