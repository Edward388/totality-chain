/-
  lib/HeckeEigen.lean — T46 shared library (G1442, agent1 T51): consequences of being a T_p-eigenvector.

  a : Nat → R with hk p c a n = λ·a_n for every n (LibHeckeOp.hk; c = p^(k−1)), p > 0:
    eig_one      a_1 = 1 ⇒ a_p = λ
    eig_coprime  p ∤ m ⇒ a_(p m) = λ·a_m                        (so a_(pm) = a_p a_m when a_1 = 1)
    eig_pow      a_(p^(r+2)) = λ·a_(p^(r+1)) − c·a_(p^r)        (Hecke recursion at prime powers, powers as iterated p·)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOp

namespace LibHeckeEigen
open DetChain LibRing LibMod LibHeckeOp

variable {R : Type} (K : CRing R)

/-- p^r as iterated multiplication p·(p·(…·1)). -/
def pp (p : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => p * pp p r

theorem eig_coprime {p m r : Nat} (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n))
    (h : md p m = r + 1) : a (p * m) = K.mul l (a m) := by
  have e := heig m
  rw [hk_nd K h] at e
  rw [← e]; lib_ring

theorem eig_one {p : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n))
    (h1 : a 1 = K.one) : a p = l := by
  have hm : md p 1 = 0 + 1 := md_of_lt (Nat.lt_trans (Nat.zero_lt_succ 0) hp1) hp1
  have e := eig_coprime K c l a heig hm
  rw [show p * 1 = p by lib_nat, h1] at e
  rw [e]; lib_ring

theorem eig_pow {p : Nat} (hp : 0 < p) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n)) (r : Nat) :
    a (pp p (r + 2)) = K.add (K.mul l (a (pp p (r + 1)))) (K.neg (K.mul c (a (pp p r)))) := by
  have e := heig (pp p (r + 1))
  rw [show pp p (r + 1) = p * pp p r from rfl, hk_mul K hp] at e
  show a (p * (p * pp p r)) = _
  rw [show pp p (r + 1) = p * pp p r from rfl, ← e]
  lib_ring

end LibHeckeEigen

#print axioms LibHeckeEigen.eig_coprime
#print axioms LibHeckeEigen.eig_one
#print axioms LibHeckeEigen.eig_pow
