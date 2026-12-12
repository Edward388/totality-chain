/-
  lib/HeckeStab.lean — T46 shared library (G1463, agent1 T51): T_p = U_p + c·V_p and p-stabilization.

    hk_split   T_p a = U_p a + c·V_p a
    hk_vp      T_p V_p a = a + c·V_(p·p) a
    p_stab     a a T_p-eigenvector with eigenvalue l, and α(l − α) = c  (α a root of X² − lX + c):
               a_α = a − (l − α)·V_p a satisfies U_p a_α = α·a_α          (the p-stabilization of a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeVd2

namespace LibHeckeStab
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibHeckeVd LibHeckeVd2

variable {R : Type} (K : CRing R)

theorem hk_split {p : Nat} (hp : 0 < p) (c : R) (a : Nat → R) (n : Nat) :
    hk K p c a n = K.add (up p a n) (K.mul c (vd K p a n)) := by
  cases split (p := p) (n := n) hp with
  | inl h =>
    obtain ⟨r, hr⟩ := h
    rw [hk_nd K hr, vd_nd K hr]
    show K.add (a (p * n)) K.zero = K.add (a (p * n)) (K.mul c K.zero)
    lib_ring
  | inr h =>
    generalize dv p n = u at h
    subst h
    rw [hk_mul K hp, vd_mul K hp]
    rfl

theorem hk_vp {p : Nat} (hp : 0 < p) (c : R) (a : Nat → R) (n : Nat) :
    hk K p c (vd K p a) n = K.add (a n) (K.mul c (vd K (p * p) a n)) := by
  rw [hk_split K hp, up_vd K hp, ← vd_vd K hp hp]

def stab (p : Nat) (b : R) (a : Nat → R) (n : Nat) : R := K.add (a n) (K.neg (K.mul b (vd K p a n)))

theorem p_stab {p : Nat} (hp : 0 < p) (c l al : R) (a : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (hroot : K.mul al (K.add l (K.neg al)) = c) (n : Nat) :
    up p (stab K p (K.add l (K.neg al)) a) n = K.mul al (stab K p (K.add l (K.neg al)) a n) := by
  have e := heig n
  rw [hk_split K hp] at e
  show K.add (a (p * n)) (K.neg (K.mul (K.add l (K.neg al)) (vd K p a (p * n))))
    = K.mul al (K.add (a n) (K.neg (K.mul (K.add l (K.neg al)) (vd K p a n))))
  rw [vd_mul K hp]
  have e2 : a (p * n) = K.add (K.mul l (a n)) (K.neg (K.mul c (vd K p a n))) := by
    rw [← e]; show a (p * n) = K.add (K.add (a (p * n)) (K.mul c (vd K p a n))) (K.neg (K.mul c (vd K p a n))); lib_ring
  rw [e2, ← hroot]
  generalize vd K p a n = V
  generalize a n = A
  lib_ring

end LibHeckeStab

#print axioms LibHeckeStab.hk_split
#print axioms LibHeckeStab.hk_vp
#print axioms LibHeckeStab.p_stab
