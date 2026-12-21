/-
  lib/HeckeLevel.lean — T46 shared library (G1465, agent1 T51): level-N multiplicativity (U_p at bad primes).

    hk_zero       T_p with weight factor 0 is U_p
    up_to_hk      a U_p-eigenvector is a T_p-eigenvector for the factor 0
    hecke_mult_level   T_q-eigenvector (factor c q) at every good prime and U_q-eigenvector at every bad prime
                  (bad q, a decidable-free predicate given as a function bad : Nat → Bool), a_1 = 1
                  ⇒ a(mn) = a(m)a(n) for coprime m, n      (newforms of level N with nebentypus: c q = χ(q)q^(k−1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMult
import lib.HeckeLin

namespace LibHeckeLevel
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibPrimePow

variable {R : Type} (K : CRing R)

theorem hk_zero (p : Nat) (a : Nat → R) (n : Nat) : hk K p K.zero a n = up p a n := by
  unfold hk
  cases Nat.beq (md p n) 0
  · show K.add (a (p * n)) K.zero = a (p * n); lib_ring
  · show K.add (a (p * n)) (K.mul K.zero (a (dv p n))) = a (p * n); lib_ring

theorem up_to_hk (p : Nat) (l : R) (a : Nat → R) (h : ∀ n, up p a n = K.mul l (a n)) (n : Nat) :
    hk K p K.zero a n = K.mul l (a n) := by
  rw [hk_zero, h]

def cl (bad : Nat → Bool) (c : Nat → R) (q : Nat) : R := cond (bad q) K.zero (c q)

theorem hecke_mult_level (bad : Nat → Bool) (c l : Nat → R) (a : Nat → R)
    (hgood : ∀ q, Prime q → bad q = false → ∀ n, hk K q (c q) a n = K.mul (l q) (a n))
    (hbad : ∀ q, Prime q → bad q = true → ∀ n, up q a n = K.mul (l q) (a n)) (h1 : a 1 = K.one)
    {m n : Nat} (hm : 0 < m) (hcop : ∀ q, Prime q → q ∣ m → ¬ q ∣ n) : a (m * n) = K.mul (a m) (a n) := by
  refine LibHeckeMult.hecke_mult K (cl K bad c) l a (fun q hq k => ?_) h1 hm hcop
  unfold cl
  cases hb : bad q
  · exact hgood q hq hb k
  · exact up_to_hk K q (l q) a (hbad q hq hb) k

end LibHeckeLevel

#print axioms LibHeckeLevel.hk_zero
#print axioms LibHeckeLevel.up_to_hk
#print axioms LibHeckeLevel.hecke_mult_level
