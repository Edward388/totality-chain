/-
  lib/LinRootsP.lean — T46 shared library: the roots of an additive polynomial L_c (lib/LinPolyP) form a
  subspace over the prime field (and over every scalar fixed by the Frobenius).
    root_zero, root_add, root_neg, root_sub, root_castN, root_fixed
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinPolyP

namespace LibLinRootsP
open DetChain LibRing LibLinPolyP

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (c : List R)

theorem root_zero : linEv K k c K.zero = K.zero := lin_zero K k c

include hp hc in
theorem root_add (a b : R) (ha : linEv K k c a = K.zero) (hb : linEv K k c b = K.zero) :
    linEv K k c (K.add a b) = K.zero := by
  rw [lin_add K k hp hc, ha, hb]; lib_ring

include hp hc in
theorem root_neg (a : R) (ha : linEv K k c a = K.zero) : linEv K k c (K.neg a) = K.zero := by
  rw [lin_neg K k hp hc, ha]; lib_ring

include hp hc in
theorem root_sub (a b : R) (ha : linEv K k c a = K.zero) (hb : linEv K k c b = K.zero) :
    linEv K k c (sub K a b) = K.zero :=
  root_add K k hp hc c a (K.neg b) ha (root_neg K k hp hc c b hb)

theorem root_fixed (s a : R) (hs : pw K s (k + 1) = s) (ha : linEv K k c a = K.zero) :
    linEv K k c (K.mul s a) = K.zero := by
  rw [lin_fixed K k s hs, ha]; lib_ring

include hp hc in
theorem root_castN (i : Nat) (a : R) (ha : linEv K k c a = K.zero) : linEv K k c (K.mul (castN K i) a) = K.zero := by
  rw [lin_castN K k hp hc, ha]; lib_ring

end LibLinRootsP

#print axioms LibLinRootsP.root_zero
#print axioms LibLinRootsP.root_add
#print axioms LibLinRootsP.root_neg
#print axioms LibLinRootsP.root_sub
#print axioms LibLinRootsP.root_fixed
#print axioms LibLinRootsP.root_castN
