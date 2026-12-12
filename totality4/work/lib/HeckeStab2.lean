/-
  lib/HeckeStab2.lean — T46 shared library (G1464, agent1 T51): U_p on the old space {a, V_p a} of a T_p-eigenvector.

    up_old     U_p a = l·a − c·V_p a,   (and U_p V_p a = a: LibHeckeVd.up_vd)
    up_quad    U_p U_p a = l·U_p a − c·a       (U_p satisfies X² − lX + c on the old space)
    up_stab_b  the second stabilization: a − α·V_p a is a U_p-eigenvector with eigenvalue l − α
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeStab

namespace LibHeckeStab2
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibHeckeVd LibHeckeStab

variable {R : Type} (K : CRing R)

theorem up_old {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (n : Nat) :
    up p a n = K.add (K.mul l (a n)) (K.neg (K.mul c (vd K p a n))) := by
  have e := heig n
  rw [hk_split K hp] at e
  rw [← e]
  generalize up p a n = U
  lib_ring

theorem up_quad {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (n : Nat) :
    up p (up p a) n = K.add (K.mul l (up p a n)) (K.neg (K.mul c (a n))) := by
  show up p a (p * n) = _
  rw [up_old K hp c l a heig (p * n), vd_mul K hp]
  rfl

theorem up_stab_b {p : Nat} (hp : 0 < p) (c l al : R) (a : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (hroot : K.mul al (K.add l (K.neg al)) = c) (n : Nat) :
    up p (stab K p al a) n = K.mul (K.add l (K.neg al)) (stab K p al a n) := by
  have hroot' : K.mul (K.add l (K.neg al)) (K.add l (K.neg (K.add l (K.neg al)))) = c := by
    rw [← hroot]; lib_ring
  have h := p_stab K hp c l (K.add l (K.neg al)) a heig hroot' n
  have hb : K.add l (K.neg (K.add l (K.neg al))) = al := by lib_ring
  rw [hb] at h
  exact h

end LibHeckeStab2

#print axioms LibHeckeStab2.up_old
#print axioms LibHeckeStab2.up_quad
#print axioms LibHeckeStab2.up_stab_b
