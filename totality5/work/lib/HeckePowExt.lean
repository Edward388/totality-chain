/-
  lib/HeckePowExt.lean — T46 shared library (G1452, agent1 T51): Hecke product rule at p^r·m.

  For a T_p-eigenvector a with a_1 = 1 and m, n prime to p with a(m)a(n) = a(mn) (e.g. from LibHeckeMult):
    hs_scale, hs_ext    linearity / pointwise congruence of the sum hs of LibHeckePowRel
    pow_mul_ext         a(p^(d+s)·m)·a(p^s·n) = Σ_{i≤s} c^i·a(p^(d+2s−2i)·mn)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowRel
import lib.HeckeMultPow

namespace LibHeckePowExt
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckePowRel LibHeckeMultPow

variable {R : Type} (K : CRing R)

theorem hs_scale (c x : R) (u : Nat → R) (d : Nat) :
    ∀ s, hs K c (fun r => K.mul (u r) x) d s = K.mul (hs K c u d s) x
  | 0 => rfl
  | s + 1 => by
    show K.add (K.mul (u (d + s + s + 2)) x) (K.mul c (hs K c (fun r => K.mul (u r) x) d s))
      = K.mul (K.add (u (d + s + s + 2)) (K.mul c (hs K c u d s))) x
    rw [hs_scale c x u d s]
    generalize u (d + s + s + 2) = U
    generalize hs K c u d s = H
    lib_ring

theorem hs_ext (c : R) (v w : Nat → R) (h : ∀ r, v r = w r) (d : Nat) :
    ∀ s, hs K c v d s = hs K c w d s
  | 0 => h d
  | s + 1 => by
    show K.add (v (d + s + s + 2)) (K.mul c (hs K c v d s)) = K.add (w (d + s + s + 2)) (K.mul c (hs K c w d s))
    rw [h, hs_ext c v w h d s]

theorem pow_mul_ext {p m n t1 t2 t3 : Nat} (hp1 : 1 < p) (c l : R) (a : Nat → R)
    (heig : ∀ k, hk K p c a k = K.mul l (a k)) (h1 : a 1 = K.one)
    (hm : md p m = t1 + 1) (hn : md p n = t2 + 1) (hmn' : md p (m * n) = t3 + 1)
    (hmn : K.mul (a m) (a n) = a (m * n)) (d s : Nat) :
    K.mul (a (pp p (d + s) * m)) (a (pp p s * n)) = hs K c (fun r => a (pp p r * (m * n))) d s := by
  have e1 : K.mul (a (pp p (d + s) * m)) (a (pp p s * n))
      = K.mul (K.mul (a (pp p (d + s))) (a (pp p s))) (K.mul (a m) (a n)) := by
    rw [mult_pow K hp1 c l a heig h1 hm, mult_pow K hp1 c l a heig h1 hn]
    generalize a (pp p (d + s)) = A
    generalize a (pp p s) = B
    generalize a m = M
    generalize a n = N
    lib_ring
  rw [e1, hecke_pow_mul K hp1 c l a heig h1 d s, hmn, ← hs_scale K c (a (m * n)) (fun r => a (pp p r)) d s]
  exact hs_ext K c _ _ (fun r => (mult_pow K hp1 c l a heig h1 hmn' r).symm) d s

end LibHeckePowExt

#print axioms LibHeckePowExt.hs_scale
#print axioms LibHeckePowExt.hs_ext
#print axioms LibHeckePowExt.pow_mul_ext
