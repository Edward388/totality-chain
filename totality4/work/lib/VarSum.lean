/-
  lib/VarSum.lean — T46 shared library: spread of a sum and of a difference (any commutative ring).

    pairSq_sum    pairSq (x + y) = pairSq x + pairSq y + 2 covPair
    pairSq_diff   pairSq (x − y) = pairSq x + pairSq y − 2 covPair
  for a list of pairs (x_i, y_i).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId
import lib.PsumVar

namespace LibVarSum
open DetChain LibRing LibCovId LibPsumVar

variable {R : Type} (K : CRing R)

theorem rowSq_sum (a : R × R) : ∀ l : List (R × R),
    rowSq K (K.add a.1 a.2) (l.map (fun p => K.add p.1 p.2)) =
      K.add (K.add (rowSq K a.1 (l.map Prod.fst)) (rowSq K a.2 (l.map Prod.snd))) (K.add (covRow K a l) (covRow K a l))
  | [] => by show K.zero = K.add (K.add K.zero K.zero) (K.add K.zero K.zero); lib_ring
  | b :: l => by
    show K.add (K.mul (sub K (K.add a.1 a.2) (K.add b.1 b.2)) (sub K (K.add a.1 a.2) (K.add b.1 b.2)))
        (rowSq K (K.add a.1 a.2) (l.map (fun p => K.add p.1 p.2))) =
      K.add (K.add (K.add (K.mul (sub K a.1 b.1) (sub K a.1 b.1)) (rowSq K a.1 (l.map Prod.fst)))
          (K.add (K.mul (sub K a.2 b.2) (sub K a.2 b.2)) (rowSq K a.2 (l.map Prod.snd))))
        (K.add (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l))
          (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l)))
    rw [rowSq_sum a l]; unfold sub; lib_ring

theorem pairSq_sum : ∀ l : List (R × R),
    pairSq K (l.map (fun p => K.add p.1 p.2)) =
      K.add (K.add (pairSq K (l.map Prod.fst)) (pairSq K (l.map Prod.snd))) (K.add (covPair K l) (covPair K l))
  | [] => by show K.zero = K.add (K.add K.zero K.zero) (K.add K.zero K.zero); lib_ring
  | a :: l => by
    show K.add (rowSq K (K.add a.1 a.2) (l.map (fun p => K.add p.1 p.2))) (pairSq K (l.map (fun p => K.add p.1 p.2))) =
      K.add (K.add (K.add (rowSq K a.1 (l.map Prod.fst)) (pairSq K (l.map Prod.fst)))
          (K.add (rowSq K a.2 (l.map Prod.snd)) (pairSq K (l.map Prod.snd))))
        (K.add (K.add (covRow K a l) (covPair K l)) (K.add (covRow K a l) (covPair K l)))
    rw [rowSq_sum K a l, pairSq_sum l]; lib_ring

theorem rowSq_diff (a : R × R) : ∀ l : List (R × R),
    rowSq K (sub K a.1 a.2) (l.map (fun p => sub K p.1 p.2)) =
      K.add (K.add (rowSq K a.1 (l.map Prod.fst)) (rowSq K a.2 (l.map Prod.snd)))
        (K.neg (K.add (covRow K a l) (covRow K a l)))
  | [] => by show K.zero = K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero)); lib_ring
  | b :: l => by
    show K.add (K.mul (sub K (sub K a.1 a.2) (sub K b.1 b.2)) (sub K (sub K a.1 a.2) (sub K b.1 b.2)))
        (rowSq K (sub K a.1 a.2) (l.map (fun p => sub K p.1 p.2))) =
      K.add (K.add (K.add (K.mul (sub K a.1 b.1) (sub K a.1 b.1)) (rowSq K a.1 (l.map Prod.fst)))
          (K.add (K.mul (sub K a.2 b.2) (sub K a.2 b.2)) (rowSq K a.2 (l.map Prod.snd))))
        (K.neg (K.add (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l))
          (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l))))
    rw [rowSq_diff a l]; unfold sub; lib_ring

theorem pairSq_diff : ∀ l : List (R × R),
    pairSq K (l.map (fun p => sub K p.1 p.2)) =
      K.add (K.add (pairSq K (l.map Prod.fst)) (pairSq K (l.map Prod.snd))) (K.neg (K.add (covPair K l) (covPair K l)))
  | [] => by show K.zero = K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero)); lib_ring
  | a :: l => by
    show K.add (rowSq K (sub K a.1 a.2) (l.map (fun p => sub K p.1 p.2))) (pairSq K (l.map (fun p => sub K p.1 p.2))) =
      K.add (K.add (K.add (rowSq K a.1 (l.map Prod.fst)) (pairSq K (l.map Prod.fst)))
          (K.add (rowSq K a.2 (l.map Prod.snd)) (pairSq K (l.map Prod.snd))))
        (K.neg (K.add (K.add (covRow K a l) (covPair K l)) (K.add (covRow K a l) (covPair K l))))
    rw [rowSq_diff K a l, pairSq_diff l]; lib_ring

end LibVarSum

#print axioms LibVarSum.pairSq_sum
#print axioms LibVarSum.pairSq_diff

#print axioms LibVarSum.rowSq_sum
#print axioms LibVarSum.rowSq_diff
