/-
  lib/acc/AccMonos4.lean — T46 shared library, P vs NP cell 5' (round 1631, piece (d3) of mod3_lower2): the size of
  the monomial list of AccSmol3/AccSmol4 and distinctness of filtered cubes. The monomials of length n with at most e
  ones number at most nm n (e + 1), the count of subsets of size <= e used by the binomial tail lemmas of AccFpLower
  (len_monos_le: split allV (n+1) by the first bit, nm (n+1) (e+1) = nm n (e+1) + nm n e). A duplicate-free list in
  the sense NdB is pairwise distinct for beqL (dist_of_ndB), so filtered cubes can be fed to smol_count4.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSmol4
import lib.acc.AccSmolCount

namespace LibAccMonos4
open LibAccAnf LibAccAnfGates LibAccAnfOr LibAccAnfDeg3 LibAccPigeon3 LibAccSmol3 LibAccYReduce3 LibAccYCoef
  LibAccSmolCount

theorem filt_app (D : Nat) : ∀ A B : List (List Bool), (filt D (A ++ B)).length = (filt D A).length + (filt D B).length
  | [], B => (Nat.zero_add _).symm
  | u :: A, B => by
    show (match leB (ones u) D with | true => u :: filt D (A ++ B) | false => filt D (A ++ B)).length =
      (match leB (ones u) D with | true => u :: filt D A | false => filt D A).length + (filt D B).length
    cases leB (ones u) D with
    | true =>
      show (filt D (A ++ B)).length + 1 = (filt D A).length + 1 + (filt D B).length
      rw [filt_app D A B, Nat.succ_add]
    | false => exact filt_app D A B

theorem filt_t (D : Nat) (u : List Bool) (A : List (List Bool)) (h : leB (ones u) D = true) :
    filt D (u :: A) = u :: filt D A := by
  show (match leB (ones u) D with | true => u :: filt D A | false => filt D A) = u :: filt D A
  rw [h]

theorem filt_f (D : Nat) (u : List Bool) (A : List (List Bool)) (h : leB (ones u) D = false) :
    filt D (u :: A) = filt D A := by
  show (match leB (ones u) D with | true => u :: filt D A | false => filt D A) = filt D A
  rw [h]

theorem filt_false (D : Nat) : ∀ A : List (List Bool), (filt D (mapF (List.cons false) A)).length = (filt D A).length
  | [] => rfl
  | u :: A => by
    show (filt D ((false :: u) :: mapF (List.cons false) A)).length = (filt D (u :: A)).length
    have hu : leB (ones (false :: u)) D = leB (ones u) D := rfl
    cases e : leB (ones u) D with
    | true =>
      rw [filt_t D u A e, filt_t D (false :: u) _ (hu.trans e)]
      exact congrArg Nat.succ (filt_false D A)
    | false =>
      rw [filt_f D u A e, filt_f D (false :: u) _ (hu.trans e)]
      exact filt_false D A

theorem filt_true0 : ∀ A : List (List Bool), (filt 0 (mapF (List.cons true) A)).length = 0
  | [] => rfl
  | _ :: A => filt_true0 A

theorem filt_true (D : Nat) : ∀ A : List (List Bool),
    (filt (D + 1) (mapF (List.cons true) A)).length = (filt D A).length
  | [] => rfl
  | u :: A => by
    show (filt (D + 1) ((true :: u) :: mapF (List.cons true) A)).length = (filt D (u :: A)).length
    have hu : leB (ones (true :: u)) (D + 1) = leB (ones u) D := rfl
    cases e : leB (ones u) D with
    | true =>
      rw [filt_t D u A e, filt_t (D + 1) (true :: u) _ (hu.trans e)]
      exact congrArg Nat.succ (filt_true D A)
    | false =>
      rw [filt_f D u A e, filt_f (D + 1) (true :: u) _ (hu.trans e)]
      exact filt_true D A

/-- **at most nm n (e + 1) monomials of length n and degree <= e.** -/
theorem len_monos_le : ∀ (n e : Nat), (monos n e).length ≤ nm n (e + 1)
  | 0, e => by
    show (filt e [[]]).length ≤ 1
    cases h : leB (ones []) e with
    | true => rw [filt_t e [] [] h]; exact Nat.le_refl 1
    | false => rw [filt_f e [] [] h]; exact Nat.zero_le 1
  | n + 1, e => by
    show (filt e (mapF (List.cons false) (allV n) ++ mapF (List.cons true) (allV n))).length ≤ nm n (e + 1) + nm n e
    rw [filt_app, filt_false]
    refine Nat.add_le_add (len_monos_le n e) ?_
    match e with
    | 0 => rw [filt_true0]; exact Nat.zero_le _
    | e' + 1 => rw [filt_true]; exact len_monos_le n e'

/-- **NdB lists are pairwise distinct.** -/
theorem dist_of_ndB : ∀ S : List (List Bool), NdB S → DistG beqL S
  | [], _ => DistG.nil
  | s :: S, h => DistG.cons (fun t ht => by
      cases e : beqL t s with
      | false => rfl
      | true => exact absurd (beqL_eq t s e ▸ ht) h.1) (dist_of_ndB S h.2)

end LibAccMonos4

#print axioms LibAccMonos4.filt_app
#print axioms LibAccMonos4.filt_t
#print axioms LibAccMonos4.filt_f
#print axioms LibAccMonos4.filt_false
#print axioms LibAccMonos4.filt_true0
#print axioms LibAccMonos4.filt_true
#print axioms LibAccMonos4.len_monos_le
#print axioms LibAccMonos4.dist_of_ndB
