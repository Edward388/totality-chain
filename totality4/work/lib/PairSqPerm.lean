/-
  lib/PairSqPerm.lean — T46 shared library: the pair-square sum is invariant under permutations.

    perm_length   l ~ l' ⇒ length l = length l'
    pairSq_eq     pairSq l = n p_2 − p_1²
    pairSq_perm   l ~ l' ⇒ Σ_{i<j}(x_i − x_j)² is the same
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumVar
import lib.SymPerm

namespace LibPairSqPerm
open DetChain LibRing LibNewton LibPsumVar

variable {R : Type} (K : CRing R)

theorem perm_length {A : Type} {l l' : List A} (h : List.Perm l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem pairSq_eq (l : List R) :
    pairSq K l = K.add (K.mul (castN K l.length) (psum K l 2)) (K.neg (K.mul (psum K l 1) (psum K l 1))) := by
  rw [psum_var K l]; lib_ring

theorem pairSq_perm {l l' : List R} (h : List.Perm l l') : pairSq K l = pairSq K l' := by
  rw [pairSq_eq K l, pairSq_eq K l', perm_length h, LibSymPerm.psum_perm K h 2, LibSymPerm.psum_perm K h 1]

end LibPairSqPerm

#print axioms LibPairSqPerm.perm_length
#print axioms LibPairSqPerm.pairSq_eq
#print axioms LibPairSqPerm.pairSq_perm
