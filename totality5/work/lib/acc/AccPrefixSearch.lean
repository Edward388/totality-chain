/-
  lib/acc/AccPrefixSearch.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, step H1):
  self-reduction for the hard function. For a predicate P on words of length N and an extension oracle ext
  (ext p = true exactly when some extension of the prefix p of length N satisfies P), the bit-by-bit search srch
  returns a word of length N satisfying P after N oracle calls. With P T := "T agrees with every table of the class in
  fewer than K places" (hard_exists makes ext [] = true), the hard function's table is computed by 2^q calls to a Σ2
  extension question; the decision of that question is the remaining uniform input.
    srch, srch_len, srch_spec, srch_far
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccHardExists

namespace LibAccPrefixSearch
open LibAccAFCode LibAccHardExists LibAccTailCount LibAccEwAvg

def srch (ext : List Bool → Bool) : Nat → List Bool → List Bool
  | 0, p => p
  | k + 1, p => match ext (p ++ [false]) with
    | true => srch ext k (p ++ [false])
    | false => srch ext k (p ++ [true])

theorem len_app1 (p : List Bool) (b : Bool) : (p ++ [b]).length = p.length + 1 :=
  LibAccCodeCost.len_app p [b]

theorem app_cons (p s : List Bool) (b : Bool) : (p ++ [b]) ++ s = p ++ (b :: s) :=
  app_assoc' p [b] s

theorem srch_len (ext : List Bool → Bool) : ∀ (k : Nat) (p : List Bool), (srch ext k p).length = p.length + k
  | 0, _ => rfl
  | k + 1, p => by
    show (match ext (p ++ [false]) with
      | true => srch ext k (p ++ [false])
      | false => srch ext k (p ++ [true])).length = p.length + (k + 1)
    cases ext (p ++ [false]) with
    | true => rw [srch_len ext k, len_app1]; lib_nat
    | false => rw [srch_len ext k, len_app1]; lib_nat

theorem app_nil' : ∀ p : List Bool, p ++ [] = p
  | [] => rfl
  | x :: p => congrArg (x :: ·) (app_nil' p)

/-- **The prefix search finds a word satisfying P.** -/
theorem srch_spec (P : List Bool → Prop) (N : Nat) (ext : List Bool → Bool)
    (hsound : ∀ p, ext p = true → ∃ s, (p ++ s).length = N ∧ P (p ++ s))
    (hcomp : ∀ p s, (p ++ s).length = N → P (p ++ s) → ext p = true) :
    ∀ (k : Nat) (p : List Bool), p.length + k = N → ext p = true → P (srch ext k p)
  | 0, p, hk, he => by
    match hsound p he with
    | ⟨s, hl, hP⟩ =>
      cases s with
      | nil => show P p; rw [← app_nil' p]; exact hP
      | cons b s =>
        have h1 : p.length + (s.length + 1) = p.length + 0 :=
          (LibAccCodeCost.len_app p (b :: s)).symm.trans (hl.trans hk.symm)
        exact absurd (Nat.add_left_cancel' h1) (fun h => Nat.noConfusion h)
  | k + 1, p, hk, he => by
    show P (match ext (p ++ [false]) with
      | true => srch ext k (p ++ [false])
      | false => srch ext k (p ++ [true]))
    have hk' : (p ++ [false]).length + k = N := by rw [len_app1]; exact (show p.length + 1 + k = p.length + (k + 1) by lib_nat).trans hk
    have hk'' : (p ++ [true]).length + k = N := by rw [len_app1]; exact (show p.length + 1 + k = p.length + (k + 1) by lib_nat).trans hk
    cases hf : ext (p ++ [false]) with
    | true => exact srch_spec P N ext hsound hcomp k (p ++ [false]) hk' hf
    | false =>
      refine srch_spec P N ext hsound hcomp k (p ++ [true]) hk'' ?_
      match hsound p he with
      | ⟨s, hl, hP⟩ =>
        cases s with
        | nil =>
          have h1 : p.length + 0 = p.length + (k + 1) := (LibAccCodeCost.len_app p []).symm.trans (hl.trans hk.symm)
          exact absurd (Nat.add_left_cancel' h1) (fun h => Nat.noConfusion h)
        | cons b s =>
          cases b with
          | false =>
            have hl2 : ((p ++ [false]) ++ s).length = N := (app_cons p s false).symm ▸ hl
            have := hcomp (p ++ [false]) s hl2 ((app_cons p s false).symm ▸ hP)
            rw [hf] at this; exact Bool.noConfusion this
          | true =>
            exact hcomp (p ++ [true]) s ((app_cons p s true).symm ▸ hl) ((app_cons p s true).symm ▸ hP)
where
  Nat.add_left_cancel' {a b c : Nat} (h : a + b = a + c) : b = c := by
    induction a generalizing b c with
    | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
    | succ a ih => exact ih (by rw [Nat.succ_add, Nat.succ_add] at h; exact Nat.succ.inj h)

end LibAccPrefixSearch

#print axioms LibAccPrefixSearch.len_app1
#print axioms LibAccPrefixSearch.app_cons
#print axioms LibAccPrefixSearch.srch_len
#print axioms LibAccPrefixSearch.app_nil'
#print axioms LibAccPrefixSearch.srch_spec
