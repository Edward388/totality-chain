/-
  lib/HeckeMultPow.lean — T46 shared library (G1443, agent1 T51): eigenvector coefficients are multiplicative across p^r and m (p ∤ m).

  a : Nat → R with hk p c a n = λ·a_n for every n (LibHeckeOp), a_1 = 1, p > 1, p ∤ m:
    mult_pow   a_(p^r · m) = a_(p^r) · a_m      for every r       (p^r = LibHeckeEigen.pp p r)
  (two-step induction on r: the eigen relation at n = p^(r+1) m and eig_pow.)  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeEigen

namespace LibHeckeMultPow
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen

variable {R : Type} (K : CRing R)

theorem mult_pow2 {p m s : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n))
    (h1 : a 1 = K.one) (hm : md p m = s + 1) : ∀ r,
    a (pp p r * m) = K.mul (a (pp p r)) (a m) ∧ a (pp p (r + 1) * m) = K.mul (a (pp p (r + 1))) (a m)
  | 0 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
    have e0 : pp p 0 * m = m := by show 1 * m = m; lib_nat
    have e1 : pp p 1 * m = p * m := by show p * 1 * m = p * m; lib_nat
    refine ⟨?_, ?_⟩
    · rw [e0, show pp p 0 = 1 from rfl, h1]; lib_ring
    · rw [e1, eig_coprime K c l a heig hm, show pp p 1 = p * 1 from rfl, show p * 1 = p by lib_nat, eig_one K hp1 c l a heig h1]
  | r + 1 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
    obtain ⟨ih0, ih1⟩ := mult_pow2 hp1 c l a heig h1 hm r
    refine ⟨ih1, ?_⟩
    have e := heig (pp p (r + 1) * m)
    rw [show pp p (r + 1) * m = p * (pp p r * m) by show p * pp p r * m = p * (pp p r * m); lib_nat, hk_mul K hp0] at e
    have ep := eig_pow K hp0 c l a heig r
    have ex : pp p (r + 1 + 1) * m = p * (p * (pp p r * m)) := by
      show p * (p * pp p r) * m = p * (p * (pp p r * m)); lib_nat
    have ex1 : pp p (r + 1) * m = p * (pp p r * m) := by show p * pp p r * m = p * (pp p r * m); lib_nat
    rw [ex]
    rw [ex1] at ih1
    rw [show r + 1 + 1 = r + 2 from rfl, ep]
    have e' : a (p * (p * (pp p r * m))) = K.add (K.mul l (a (p * (pp p r * m)))) (K.neg (K.mul c (a (pp p r * m)))) := by
      rw [← e]; lib_ring
    rw [e', ih1, ih0]
    lib_ring

theorem mult_pow {p m s : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n))
    (h1 : a 1 = K.one) (hm : md p m = s + 1) (r : Nat) : a (pp p r * m) = K.mul (a (pp p r)) (a m) :=
  (mult_pow2 K hp1 c l a heig h1 hm r).1

end LibHeckeMultPow

#print axioms LibHeckeMultPow.mult_pow2
#print axioms LibHeckeMultPow.mult_pow
