/-
  lib/Samuelson.lean — T46 shared library: Samuelson's inequality (ordered ring, no sign conditions).

    psum_diff1   p_1(a − x) = m a − p_1(x)        (m = length of x)
    psum_diff2   p_2(a − x) = rowSq a x
    samuelson    l = a :: x, x of length m:  (n a − p_1(l))² ≤ m · Σ_{i<j}(l_i − l_j)²     (n = m + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSqBound
import lib.PsumVarLe
import lib.PsumPowMeanJ

namespace LibSamuelson
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_diff1 (a : R) : ∀ l : List R,
    psum K (l.map (fun b => sub K a b)) 1 = K.add (K.mul (castN K l.length) a) (K.neg (psum K l 1))
  | [] => by show K.zero = K.add (K.mul K.zero a) (K.neg K.zero); lib_ring
  | b :: l => by
    show K.add (K.mul K.one (sub K a b)) (psum K (l.map (fun b => sub K a b)) 1) =
      K.add (K.mul (K.add K.one (castN K l.length)) a) (K.neg (K.add (K.mul K.one b) (psum K l 1)))
    rw [psum_diff1 a l]; unfold sub; lib_ring

theorem psum_diff2 (a : R) : ∀ l : List R, psum K (l.map (fun b => sub K a b)) 2 = rowSq K a l
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (K.mul K.one (sub K a b)) (sub K a b)) (psum K (l.map (fun b => sub K a b)) 2) =
      K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l)
    rw [psum_diff2 a l]; lib_ring

theorem samuelson (a : R) (l : List R) (m : Nat) (hm : l.length = m) :
    O.le (K.mul (K.add (K.mul (castN K (m + 1)) a) (K.neg (psum K (a :: l) 1)))
        (K.add (K.mul (castN K (m + 1)) a) (K.neg (psum K (a :: l) 1))))
      (K.mul (castN K m) (pairSq K (a :: l))) := by
  have h := LibPsumVarLe.psum_var_le K O (l.map (fun b => sub K a b))
  rw [psum_diff1 K a l, psum_diff2 K a l, LibPsumPowMeanJ.length_map_, hm] at h
  have e : K.add (K.mul (castN K (m + 1)) a) (K.neg (psum K (a :: l) 1)) =
      K.add (K.mul (castN K m) a) (K.neg (psum K l 1)) := by
    show K.add (K.mul (K.add K.one (castN K m)) a) (K.neg (K.add (K.mul K.one a) (psum K l 1))) =
      K.add (K.mul (castN K m) a) (K.neg (psum K l 1))
    lib_ring
  rw [e]
  have h2 := O.mul_le_mul_right _ _ _ (LibPairSqBound.rowSq_le_pairSq K O a l) (LibPsumPowMean.castN_nn K O m)
  exact O.le_trans _ _ _ h (congr_le K O (by lib_ring) (by lib_ring) h2)

end LibSamuelson

#print axioms LibSamuelson.psum_diff1
#print axioms LibSamuelson.psum_diff2
#print axioms LibSamuelson.samuelson
