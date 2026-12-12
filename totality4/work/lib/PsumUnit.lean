/-
  lib/PsumUnit.lean — T46 shared library: power sums as functions of the exponent.

    pw_succ_le     0 ≤ x ≤ 1 ⇒ x^(k+1) ≤ x^k
    pw_succ_ge     1 ≤ x     ⇒ x^k ≤ x^(k+1)
    psum_succ_le   entries in [0, 1] ⇒ p_(k+1) ≤ p_k
    psum_succ_ge   entries ≥ 1       ⇒ p_k ≤ p_(k+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumBasic

namespace LibPsumUnit
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_succ_le (x : R) (h0 : O.le K.zero x) (h1 : O.le x K.one) (k : Nat) :
    O.le (pw K x (k + 1)) (pw K x k) := by
  have h := O.mul_le_mul_right _ _ _ h1 (pw_nonneg K O x h0 k)
  show O.le (K.mul (pw K x k) x) (pw K x k)
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem pw_succ_ge (x : R) (h1 : O.le K.one x) (k : Nat) :
    O.le (pw K x k) (pw K x (k + 1)) := by
  have h0 : O.le K.zero x := O.le_trans _ _ _ (LibLCHeat.zero_le_one K O) h1
  have h := O.mul_le_mul_right _ _ _ h1 (pw_nonneg K O x h0 k)
  show O.le (pw K x k) (K.mul (pw K x k) x)
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem psum_succ_le (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    O.le (psum K l (k + 1)) (psum K l k)
  | [], _ => O.le_refl _
  | a :: l, h => O.add_le_add _ _ _ _ (pw_succ_le K O a (h a (List.Mem.head l)).1 (h a (List.Mem.head l)).2 k)
      (psum_succ_le k l (fun x hm => h x (List.Mem.tail a hm)))

theorem psum_succ_ge (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.one x) →
    O.le (psum K l k) (psum K l (k + 1))
  | [], _ => O.le_refl _
  | a :: l, h => O.add_le_add _ _ _ _ (pw_succ_ge K O a (h a (List.Mem.head l)) k)
      (psum_succ_ge k l (fun x hm => h x (List.Mem.tail a hm)))

end LibPsumUnit

#print axioms LibPsumUnit.pw_succ_le
#print axioms LibPsumUnit.pw_succ_ge
#print axioms LibPsumUnit.psum_succ_le
#print axioms LibPsumUnit.psum_succ_ge
