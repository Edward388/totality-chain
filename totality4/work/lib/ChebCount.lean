/-
  lib/ChebCount.lean — T46 shared library: Chebyshev's inequality in counting form (ordered ring).

    pw2_nn       0 ≤ y²
    cheb_count   S a sublist of the squared centred values (n x_i − p_1)², all ≥ t on S:
                 |S| · t ≤ n · Σ_{i<j}(x_i − x_j)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MarkovSub
import lib.CenteredSq
import lib.PsumPowMeanJ
import lib.PsumCS

namespace LibChebCount
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw2_nn (y : R) : O.le K.zero (pw K y 2) :=
  congr_le K O rfl (show K.mul y y = K.mul (K.mul K.one y) y by lib_ring) (LibPsumCS.sq_nn_ K O y)

theorem cheb_count (t : R) (l S : List R)
    (hS : List.Sublist S ((l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))).map (fun y => pw K y 2)))
    (ht : ∀ y, List.Mem y S → O.le t y) :
    O.le (K.mul (castN K S.length) t) (K.mul (castN K l.length) (pairSq K l)) := by
  have h := LibMarkovSub.markov_sub K O t hS
    (LibMarkovSub.map_nn K O (fun y => pw K y 2) (pw2_nn K O) _) ht
  rw [LibPsumPowMeanJ.psum_map_pw K 2 1] at h
  have h' : O.le (K.mul (castN K S.length) t)
      (psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 2) := h
  rw [LibCenteredSq.centered_sq K l] at h'
  exact h'

end LibChebCount

#print axioms LibChebCount.pw2_nn
#print axioms LibChebCount.cheb_count
