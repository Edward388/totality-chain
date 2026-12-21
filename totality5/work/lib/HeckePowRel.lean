/-
  lib/HeckePowRel.lean — T46 shared library (G1450, agent1 T51): Hecke multiplication rule at prime powers.

  For a sequence u with u 0 = 1, u 1 = l and u (r+2) = l·u (r+1) − c·u r:
    step_rel     u(d+s+1)·u(s+1) − c·u(d+s)·u(s) = u(d+2s+2)
    hs d s       Σ_{i=0}^{s} c^i·u(d+2(s−i))  (recursively: hs d (s+1) = u(d+2s+2) + c·hs d s)
    pow_mul_rel  u(d+s)·u(s) = hs d s           (T_{p^r}T_{p^s} = Σ_i p^{i(k−1)} T_{p^{r+s−2i}} on eigenvalues)
    hecke_pow_mul  the same for a T_p-eigenvector a with a_1 = 1, at u r = a(p^r).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeEigen

namespace LibHeckePowRel
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen

variable {R : Type} (K : CRing R)

def hs (c : R) (u : Nat → R) (d : Nat) : Nat → R
  | 0 => u d
  | s + 1 => K.add (u (d + s + s + 2)) (K.mul c (hs c u d s))

theorem step_rel (c l : R) (u : Nat → R) (h0 : u 0 = K.one) (h1 : u 1 = l)
    (hu : ∀ r, u (r + 2) = K.add (K.mul l (u (r + 1))) (K.neg (K.mul c (u r)))) :
    ∀ s d, K.add (K.mul (u (d + s + 1)) (u (s + 1))) (K.neg (K.mul c (K.mul (u (d + s)) (u s))))
      = u (d + s + s + 2)
  | 0, d => by
    show K.add (K.mul (u (d + 1)) (u 1)) (K.neg (K.mul c (K.mul (u d) (u 0)))) = u (d + 2)
    rw [h0, h1, hu d]
    lib_ring
  | s + 1, d => by
    have ih := step_rel c l u h0 h1 hu s (d + 2)
    rw [show d + 2 + s + s + 2 = d + (s + 1) + (s + 1) + 2 by lib_nat,
      show d + 2 + s + 1 = d + s + 1 + 2 by lib_nat, show d + 2 + s = d + s + 2 by lib_nat, hu (d + s + 1)] at ih
    rw [← ih, show d + (s + 1) + 1 = d + s + 2 from rfl, show d + (s + 1) = d + s + 1 from rfl,
      show s + 1 + 1 = s + 2 from rfl, hu s]
    generalize u (d + s + 2) = X
    generalize u (d + s + 1) = Y
    generalize u (s + 1) = y
    generalize u s = z
    lib_ring

theorem pow_mul_rel (c l : R) (u : Nat → R) (h0 : u 0 = K.one) (h1 : u 1 = l)
    (hu : ∀ r, u (r + 2) = K.add (K.mul l (u (r + 1))) (K.neg (K.mul c (u r)))) (d : Nat) :
    ∀ s, K.mul (u (d + s)) (u s) = hs K c u d s
  | 0 => by
    show K.mul (u d) (u 0) = u d
    rw [h0]; lib_ring
  | s + 1 => by
    have e := step_rel K c l u h0 h1 hu s d
    have ih := pow_mul_rel c l u h0 h1 hu d s
    show K.mul (u (d + s + 1)) (u (s + 1)) = K.add (u (d + s + s + 2)) (K.mul c (hs K c u d s))
    rw [← e, ← ih]
    generalize K.mul (u (d + s + 1)) (u (s + 1)) = P
    generalize u (d + s) = Y
    generalize u s = z
    lib_ring

theorem hecke_pow_mul {p : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (h1 : a 1 = K.one) (d s : Nat) :
    K.mul (a (pp p (d + s))) (a (pp p s)) = hs K c (fun r => a (pp p r)) d s :=
  pow_mul_rel K c l (fun r => a (pp p r)) h1
    (by show a (p * 1) = l; rw [show p * 1 = p by lib_nat]; exact eig_one K hp1 c l a heig h1)
    (fun r => eig_pow K (Nat.lt_trans (Nat.zero_lt_succ 0) hp1) c l a heig r) d s

end LibHeckePowRel

#print axioms LibHeckePowRel.step_rel
#print axioms LibHeckePowRel.pow_mul_rel
#print axioms LibHeckePowRel.hecke_pow_mul
