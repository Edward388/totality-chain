/-
  lib/PairSqShift.lean — T46 shared library: the pair-square sum Σ_{i<j}(x_i − x_j)² under translation and scaling.

    rowSq_shift    rowSq (a + c) (x + c) = rowSq a x
    pairSq_shift   pairSq (x + c) = pairSq x
    rowSq_scale    rowSq (c a) (c x) = c² rowSq a x
    pairSq_scale   pairSq (c x) = c² pairSq x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumVar

namespace LibPairSqShift
open DetChain LibRing LibPsumVar

variable {R : Type} (K : CRing R)

theorem rowSq_shift (c a : R) : ∀ l : List R, rowSq K (K.add a c) (l.map (fun x => K.add x c)) = rowSq K a l
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K (K.add a c) (K.add b c)) (sub K (K.add a c) (K.add b c)))
        (rowSq K (K.add a c) (l.map (fun x => K.add x c))) = K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l)
    rw [rowSq_shift c a l]; unfold sub; lib_ring

theorem pairSq_shift (c : R) : ∀ l : List R, pairSq K (l.map (fun x => K.add x c)) = pairSq K l
  | [] => rfl
  | a :: l => by
    show K.add (rowSq K (K.add a c) (l.map (fun x => K.add x c))) (pairSq K (l.map (fun x => K.add x c))) =
      K.add (rowSq K a l) (pairSq K l)
    rw [rowSq_shift K c a l, pairSq_shift c l]

theorem rowSq_scale (c a : R) : ∀ l : List R,
    rowSq K (K.mul c a) (l.map (fun x => K.mul c x)) = K.mul (K.mul c c) (rowSq K a l)
  | [] => by show K.zero = K.mul (K.mul c c) K.zero; lib_ring
  | b :: l => by
    show K.add (K.mul (sub K (K.mul c a) (K.mul c b)) (sub K (K.mul c a) (K.mul c b)))
        (rowSq K (K.mul c a) (l.map (fun x => K.mul c x))) =
      K.mul (K.mul c c) (K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l))
    rw [rowSq_scale c a l]; unfold sub; lib_ring

theorem pairSq_scale (c : R) : ∀ l : List R, pairSq K (l.map (fun x => K.mul c x)) = K.mul (K.mul c c) (pairSq K l)
  | [] => by show K.zero = K.mul (K.mul c c) K.zero; lib_ring
  | a :: l => by
    show K.add (rowSq K (K.mul c a) (l.map (fun x => K.mul c x))) (pairSq K (l.map (fun x => K.mul c x))) =
      K.mul (K.mul c c) (K.add (rowSq K a l) (pairSq K l))
    rw [rowSq_scale K c a l, pairSq_scale c l]; lib_ring

end LibPairSqShift

#print axioms LibPairSqShift.rowSq_shift
#print axioms LibPairSqShift.pairSq_shift
#print axioms LibPairSqShift.rowSq_scale
#print axioms LibPairSqShift.pairSq_scale
