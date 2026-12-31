/-
  lib/PairSqConst.lean — T46 shared library: constant lists have zero spread (any commutative ring).

    pairSq_rep        pairSq (c, …, c) = 0
    covPair_const_y   covPair of the pairs (x_i, c) is 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId
import lib.PsumVar

namespace LibPairSqConst
open DetChain LibRing LibCovId LibPsumVar

variable {R : Type} (K : CRing R)

theorem rowSq_rep (c : R) : ∀ n : Nat, rowSq K c (List.replicate n c) = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (K.mul (sub K c c) (sub K c c)) (rowSq K c (List.replicate n c)) = K.zero
    rw [rowSq_rep c n]; unfold sub; lib_ring

theorem pairSq_rep (c : R) : ∀ n : Nat, pairSq K (List.replicate n c) = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (rowSq K c (List.replicate n c)) (pairSq K (List.replicate n c)) = K.zero
    rw [rowSq_rep K c n, pairSq_rep c n]; lib_ring

theorem covRow_const_y (c a : R) : ∀ l : List R, covRow K (a, c) (l.map (fun x => (x, c))) = K.zero
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K a b) (sub K c c)) (covRow K (a, c) (l.map (fun x => (x, c)))) = K.zero
    rw [covRow_const_y c a l]; unfold sub; lib_ring

theorem covPair_const_y (c : R) : ∀ l : List R, covPair K (l.map (fun x => (x, c))) = K.zero
  | [] => rfl
  | a :: l => by
    show K.add (covRow K (a, c) (l.map (fun x => (x, c)))) (covPair K (l.map (fun x => (x, c)))) = K.zero
    rw [covRow_const_y K c a l, covPair_const_y c l]; lib_ring

end LibPairSqConst

#print axioms LibPairSqConst.pairSq_rep
#print axioms LibPairSqConst.covPair_const_y

#print axioms LibPairSqConst.rowSq_rep
#print axioms LibPairSqConst.covRow_const_y
