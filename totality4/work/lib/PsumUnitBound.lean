/-
  lib/PsumUnitBound.lean — T46 shared library: power sums compared with the length.

    pw_le_one     0 ≤ x ≤ 1 ⇒ x^k ≤ 1
    one_le_pw     1 ≤ x     ⇒ 1 ≤ x^k
    psum_le_len   entries in [0, 1] ⇒ p_k ≤ n
    len_le_psum   entries ≥ 1       ⇒ n ≤ p_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumUnit

namespace LibPsumUnitBound
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumUnit

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_le_one (x : R) (h0 : O.le K.zero x) (h1 : O.le x K.one) : ∀ k : Nat, O.le (pw K x k) K.one
  | 0 => O.le_refl _
  | k + 1 => O.le_trans _ _ _ (pw_succ_le K O x h0 h1 k) (pw_le_one x h0 h1 k)

theorem one_le_pw (x : R) (h1 : O.le K.one x) : ∀ k : Nat, O.le K.one (pw K x k)
  | 0 => O.le_refl _
  | k + 1 => O.le_trans _ _ _ (one_le_pw x h1 k) (pw_succ_ge K O x h1 k)

theorem psum_le_len (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    O.le (psum K l k) (castN K l.length)
  | [], _ => O.le_refl _
  | a :: l, h => by
    have ha := h a (List.Mem.head l)
    show O.le (K.add (pw K a k) (psum K l k)) (K.add K.one (castN K l.length))
    exact O.add_le_add _ _ _ _ (pw_le_one K O a ha.1 ha.2 k)
      (psum_le_len k l (fun x hm => h x (List.Mem.tail a hm)))

theorem len_le_psum (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.one x) →
    O.le (castN K l.length) (psum K l k)
  | [], _ => O.le_refl _
  | a :: l, h => by
    show O.le (K.add K.one (castN K l.length)) (K.add (pw K a k) (psum K l k))
    exact O.add_le_add _ _ _ _ (one_le_pw K O a (h a (List.Mem.head l)) k)
      (len_le_psum k l (fun x hm => h x (List.Mem.tail a hm)))

end LibPsumUnitBound

#print axioms LibPsumUnitBound.pw_le_one
#print axioms LibPsumUnitBound.one_le_pw
#print axioms LibPsumUnitBound.psum_le_len
#print axioms LibPsumUnitBound.len_le_psum
