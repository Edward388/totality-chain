/-
  lib/RobinHood.lean — T46 shared library: a Robin Hood transfer lowers the spread (ordered ring).

    rh_pt       0 ≤ t, 2t ≤ b − a:  (a + t)² + (b − t)² ≤ a² + b²
    rh_psum2    the same for p_2 of a :: b :: l
    rh_pairSq   pairSq (a + t :: b − t :: l) ≤ pairSq (a :: b :: l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSqPerm
import lib.ChebPow
import lib.PsumPowMean

namespace LibRobinHood
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem rh_pt (a b t : R) (ht : O.le K.zero t) (h : O.le (K.add t t) (sub K b a)) :
    O.le (K.add (K.mul (K.add a t) (K.add a t)) (K.mul (sub K b t) (sub K b t)))
      (K.add (K.mul a a) (K.mul b b)) := by
  have d0 := LibChebPow.sub_nn K O h
  have d : O.le K.zero (K.add (sub K (sub K b a) (K.add t t)) t) :=
    congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ d0 ht)
  have p := O.mul_nonneg _ _ ht d
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ p p)
    (O.le_refl (K.add (K.mul (K.add a t) (K.add a t)) (K.mul (sub K b t) (sub K b t))))
  exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) s

theorem rh_psum2 (a b t : R) (l : List R) (ht : O.le K.zero t) (h : O.le (K.add t t) (sub K b a)) :
    O.le (psum K (K.add a t :: sub K b t :: l) 2) (psum K (a :: b :: l) 2) := by
  show O.le (K.add (K.mul (K.mul K.one (K.add a t)) (K.add a t)) (K.add (K.mul (K.mul K.one (sub K b t)) (sub K b t)) (psum K l 2)))
    (K.add (K.mul (K.mul K.one a) a) (K.add (K.mul (K.mul K.one b) b) (psum K l 2)))
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ (rh_pt K O a b t ht h) (O.le_refl (psum K l 2)))

theorem rh_pairSq (a b t : R) (l : List R) (ht : O.le K.zero t) (h : O.le (K.add t t) (sub K b a)) :
    O.le (pairSq K (K.add a t :: sub K b t :: l)) (pairSq K (a :: b :: l)) := by
  rw [LibPairSqPerm.pairSq_eq K, LibPairSqPerm.pairSq_eq K (a :: b :: l)]
  have hp := O.mul_le_mul_right _ _ _ (rh_psum2 K O a b t l ht h) (LibPsumPowMean.castN_nn K O (l.length + 1 + 1))
  have e1 : psum K (K.add a t :: sub K b t :: l) 1 = psum K (a :: b :: l) 1 := by
    show K.add (K.mul K.one (K.add a t)) (K.add (K.mul K.one (sub K b t)) (psum K l 1)) =
      K.add (K.mul K.one a) (K.add (K.mul K.one b) (psum K l 1))
    unfold sub; lib_ring
  rw [e1]
  show O.le (K.add (K.mul (castN K (l.length + 1 + 1)) (psum K (K.add a t :: sub K b t :: l) 2))
      (K.neg (K.mul (psum K (a :: b :: l) 1) (psum K (a :: b :: l) 1))))
    (K.add (K.mul (castN K (l.length + 1 + 1)) (psum K (a :: b :: l) 2))
      (K.neg (K.mul (psum K (a :: b :: l) 1) (psum K (a :: b :: l) 1))))
  exact O.add_le_add _ _ _ _ (congr_le K O (by lib_ring) (by lib_ring) hp)
    (O.le_refl _)

end LibRobinHood

#print axioms LibRobinHood.rh_pt
#print axioms LibRobinHood.rh_psum2
#print axioms LibRobinHood.rh_pairSq
