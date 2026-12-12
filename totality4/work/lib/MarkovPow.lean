/-
  lib/MarkovPow.lean — T46 shared library: Markov's inequality for power sums (ordered ring).

    psum_ge_rep   0 ≤ t ≤ x_i on S:  |S| · t^k ≤ p_k(S)
    markov_pow    S ⊑ l, entries of l ≥ 0, 0 ≤ t ≤ x on S:  |S| · t^k ≤ p_k(l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSqSublist

namespace LibMarkovPow
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_ge_rep (t : R) (ht : O.le K.zero t) (k : Nat) : ∀ S : List R, (∀ x, List.Mem x S → O.le t x) →
    O.le (K.mul (castN K S.length) (pw K t k)) (psum K S k)
  | [], _ => by
    show O.le (K.mul K.zero (pw K t k)) K.zero
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.zero)
  | a :: S, h => by
    show O.le (K.mul (K.add K.one (castN K S.length)) (pw K t k)) (K.add (pw K a k) (psum K S k))
    exact congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (pw_mono K O a t ht (h a (List.Mem.head S)) k)
        (psum_ge_rep t ht k S (fun x hm => h x (List.Mem.tail a hm))))

theorem markov_pow (t : R) (ht : O.le K.zero t) (k : Nat) {S l : List R} (hS : List.Sublist S l)
    (hl : ∀ x, List.Mem x l → O.le K.zero x) (h : ∀ x, List.Mem x S → O.le t x) :
    O.le (K.mul (castN K S.length) (pw K t k)) (psum K l k) :=
  O.le_trans _ _ _ (psum_ge_rep K O t ht k S h) (LibPairSqSublist.psum_sub K O k hS hl)

end LibMarkovPow

#print axioms LibMarkovPow.psum_ge_rep
#print axioms LibMarkovPow.markov_pow
