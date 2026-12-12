/-
  lib/HHTP2.lean — T46 shared library: complete homogeneous sums of nonnegative numbers form a TP2 sequence.

    hh_tp2   x_i ≥ 0, some x_i ≠ 0:  h_s h_{s+k+1} ≤ h_{s+1} h_{s+k}       (decidable zero test)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHLCnn
import lib.LCSuper

namespace LibHHTP2
open DetChain LibRing YMChain LibHDual LibHHLCnn LibLCSuper

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hh_tp2 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) (hy : ∃ y, List.Mem y l ∧ y ≠ K.zero) (s k : Nat) :
    O.le (K.mul (hh K l s) (hh K l (s + k + 1))) (K.mul (hh K l (s + 1)) (hh K l (s + k))) :=
  lc_tp2 K O (hh K l) (s + k + 1) (fun j _ => hh_pos_of K O h10 l hx hy j)
    (fun j _ => hh_lc_nn K O hdec h10 l hx j) s k (Nat.le_refl _)

end LibHHTP2

#print axioms LibHHTP2.hh_tp2
