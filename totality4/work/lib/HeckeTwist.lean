/-
  lib/HeckeTwist.lean — T46 shared library (G1451, agent1 T51): twisting Hecke eigenvectors by a multiplicative character.

  For χ with χ(p·m) = χ(p)·χ(m) and b n = χ(n)·a(n):
    hk_twist    T_p with weight factor χ(p)²c applied to b equals χ(p)·χ(n)·(T_p a)(n)
    eig_twist   a a T_p-eigenvector (eigenvalue l, factor c) ⇒ b is a T_p-eigenvector
                with eigenvalue χ(p)·l and factor χ(p)²·c  (the twist f ⊗ χ on q-expansions).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOp

namespace LibHeckeTwist
open DetChain LibRing LibMod LibHeckeOp

variable {R : Type} (K : CRing R)

def tw (χ a : Nat → R) (n : Nat) : R := K.mul (χ n) (a n)

theorem hk_twist {p : Nat} (hp : 0 < p) (χ : Nat → R) (hchi : ∀ m, χ (p * m) = K.mul (χ p) (χ m))
    (c : R) (a : Nat → R) (n : Nat) :
    hk K p (K.mul (K.mul (χ p) (χ p)) c) (tw K χ a) n = K.mul (K.mul (χ p) (χ n)) (hk K p c a n) := by
  cases split (n := n) hp with
  | inl h =>
    obtain ⟨r, hr⟩ := h
    rw [hk_nd K hr, hk_nd K hr]
    show K.add (K.mul (χ (p * n)) (a (p * n))) K.zero = _
    rw [hchi n]
    lib_ring
  | inr h =>
    generalize dv p n = u at h
    subst h
    rw [hk_mul K hp, hk_mul K hp]
    show K.add (K.mul (χ (p * (p * u))) (a (p * (p * u)))) (K.mul (K.mul (K.mul (χ p) (χ p)) c) (K.mul (χ u) (a u))) = _
    rw [hchi (p * u), hchi u]
    generalize χ p = x
    generalize χ u = y
    generalize a (p * (p * u)) = A
    generalize a u = B
    lib_ring

theorem eig_twist {p : Nat} (hp : 0 < p) (χ : Nat → R) (hchi : ∀ m, χ (p * m) = K.mul (χ p) (χ m))
    (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n)) (n : Nat) :
    hk K p (K.mul (K.mul (χ p) (χ p)) c) (tw K χ a) n = K.mul (K.mul (χ p) l) (tw K χ a n) := by
  rw [hk_twist K hp χ hchi c a n, heig n]
  show _ = K.mul (K.mul (χ p) l) (K.mul (χ n) (a n))
  lib_ring

end LibHeckeTwist

#print axioms LibHeckeTwist.hk_twist
#print axioms LibHeckeTwist.eig_twist
