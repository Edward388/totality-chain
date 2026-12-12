/-
  ym/SignedProd — T45, G78m route (f), part 6c(a): signed integers on the box [0, 2N] (a = i − N) without ℤ.
    rot2      2 (|i−N|² + |l−N|²) = |i+l−2N|² + |i−l|²                   (rotation, in ℕ)
    cN_dist   cN(|x−y|²) = (cN x − cN y)²
    sprod     4 (i − N)(l − N) = |i+l−2N|² − |i−l|²                      (in the ring)
  With w_i = (i − N) Q^{|i−N|²} (odd extension of the heat kernel weight), 4 w_i w_l = (S² − D²) Q^{(S²+D²)/2},
  S = i + l − 2N, D = i − l: the U(1) convolution of heat kernels is a Gaussian in (S, D) — the input of the
  CgSplit tail formula. Lean 4 core only, no axioms.
-/
import ym.ThetaHeat3

namespace SignedProd

open YMChain LinkIntegral SU2Char CgSplit ThetaDup

variable {R : Type} (K : DetChain.CRing R)

theorem rot2 (i l N : Nat) :
    2 * (dist i N * dist i N + dist l N * dist l N) = dist (i + l) (2 * N) * dist (i + l) (2 * N) + dist i l * dist i l := by
  have h1 := dsqN i N
  have h2 := dsqN l N
  have h3 := dsqN (i + l) (2 * N)
  have h4 := dsqN i l
  generalize dist i N = u at h1 ⊢
  generalize dist l N = v at h2 ⊢
  generalize dist (i + l) (2 * N) = s at h3 ⊢
  generalize dist i l = t at h4 ⊢
  apply add_rc (4 * (i * N) + 4 * (l * N) + 2 * (i * l))
  rw [show 2 * (u * u + v * v) + (4 * (i * N) + 4 * (l * N) + 2 * (i * l))
      = 2 * (u * u + 2 * (i * N)) + 2 * (v * v + 2 * (l * N)) + 2 * (i * l) by lib_nat, h1, h2,
    show s * s + t * t + (4 * (i * N) + 4 * (l * N) + 2 * (i * l))
      = (s * s + 2 * ((i + l) * (2 * N))) + (t * t + 2 * (i * l)) by lib_nat, h3, h4]
  lib_nat

/-- cN(|x−y|²) = (cN x − cN y)² -/
theorem cN_dist (x y : Nat) :
    cN K (dist x y * dist x y) = K.mul (K.add (cN K x) (K.neg (cN K y))) (K.add (cN K x) (K.neg (cN K y))) := by
  have h := congrArg (cN K) (dsqN x y)
  rw [cN_add, cN_add, SU2CharExp.cN_mul K 2 (x * y), SU2CharExp.cN_mul K x y, SU2CharExp.cN_mul K x x,
    SU2CharExp.cN_mul K y y] at h
  have e : cN K (dist x y * dist x y)
      = K.add (K.add (cN K (dist x y * dist x y)) (K.mul (cN K 2) (K.mul (cN K x) (cN K y))))
          (K.neg (K.mul (cN K 2) (K.mul (cN K x) (cN K y)))) := by lib_ring
  rw [e, h, show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
  generalize cN K x = X
  generalize cN K y = Y
  lib_ring

/-- **signed product on the box**: 4 (i − N)(l − N) = |i+l−2N|² − |i−l|² -/
theorem sprod (i l N : Nat) :
    K.mul (cN K 4) (K.mul (K.add (cN K i) (K.neg (cN K N))) (K.add (cN K l) (K.neg (cN K N))))
      = K.add (cN K (dist (i + l) (2 * N) * dist (i + l) (2 * N))) (K.neg (cN K (dist i l * dist i l))) := by
  rw [cN_dist, cN_dist, cN_add, SU2CharExp.cN_mul K 2 N,
    show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl,
    show cN K 4 = K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) from rfl]
  generalize cN K i = I
  generalize cN K l = Lc
  generalize cN K N = Nn
  lib_ring

end SignedProd

#print axioms SignedProd.rot2
#print axioms SignedProd.cN_dist
#print axioms SignedProd.sprod
