/-
  ym/VAlphaHd4 — T45, G56e-4b5f (a), W-pos single-ball route, step W1: the Boole-4 head of α_L = Alt_{L+1}(G)
  (G the reversed sequence of VAlphaRev, L = 3 + D) as an explicit sum of powers of Z:
      lo_at, hi_at   the end values of G (VAlphaEnds.gr_lo, gr_hi) at any index written as r + D′ or i + L + 1
      head_alpha     head_4(G, L + 1) = Σ_r c_r (Z^((L−r)²) − Z^((L−r+1)²)) − (−1)^(L+1) Σ_r c_r (Z^((r+1)²) − Z^(r²)),
                     c = (15, −11, 5, −1)   (VBoHead4.head4_eq)
  Lean 4 core only, no axioms.
-/
import ym.VAlphaEnds
import ym.VBoHead4

namespace VAlphaHd4

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem lo_at (Z : R) (L r D : Nat) (h : L = r + D) :
    VAlphaRev.Gr K Z L r = K.add (pw K Z (D * D)) (K.neg (pw K Z ((D + 1) * (D + 1)))) := by
  subst h; exact VAlphaEnds.gr_lo K Z r D

theorem hi_at (Z : R) (L i j : Nat) (h : j = i + L + 1) :
    VAlphaRev.Gr K Z L j = K.add (pw K Z ((i + 1) * (i + 1))) (K.neg (pw K Z (i * i))) := by
  subst h; exact VAlphaEnds.gr_hi K Z L i

/-- **the Boole-4 head of α_L in powers of Z** -/
theorem head_alpha (Z : R) (D : Nat) :
    BooleAlt.head K (VAlphaRev.Gr K Z (3 + D)) (3 + D + 1) 4 =
      K.add (K.add (K.add (K.add (K.mul (cN K 15) (K.add (pw K Z ((3 + D) * (3 + D))) (K.neg (pw K Z ((3 + D + 1) * (3 + D + 1)))))) (K.neg (K.mul (cN K 11) (K.add (pw K Z ((2 + D) * (2 + D))) (K.neg (pw K Z ((2 + D + 1) * (2 + D + 1)))))))) (K.mul (cN K 5) (K.add (pw K Z ((1 + D) * (1 + D))) (K.neg (pw K Z ((1 + D + 1) * (1 + D + 1))))))) (K.neg (K.mul (cN K 1) (K.add (pw K Z (D * D)) (K.neg (pw K Z ((D + 1) * (D + 1))))))))
      (K.neg (K.mul (AltSplit.sgn K (3 + D + 1)) (K.add (K.add (K.add (K.mul (cN K 15) (K.add (pw K Z ((0 + 1) * (0 + 1))) (K.neg (pw K Z (0 * 0))))) (K.neg (K.mul (cN K 11) (K.add (pw K Z ((1 + 1) * (1 + 1))) (K.neg (pw K Z (1 * 1))))))) (K.mul (cN K 5) (K.add (pw K Z ((2 + 1) * (2 + 1))) (K.neg (pw K Z (2 * 2)))))) (K.neg (K.mul (cN K 1) (K.add (pw K Z ((3 + 1) * (3 + 1))) (K.neg (pw K Z (3 * 3))))))))) := by
  rw [VBoHead4.head4_eq]
  unfold VBoHead4.hsum
  rw [lo_at K Z (3 + D) 0 (3 + D) (by lib_nat)]
  rw [lo_at K Z (3 + D) (0 + 1) (2 + D) (by lib_nat)]
  rw [lo_at K Z (3 + D) (0 + 2) (1 + D) (by lib_nat)]
  rw [lo_at K Z (3 + D) (0 + 3) D (by lib_nat)]
  rw [hi_at K Z (3 + D) 0 (3 + D + 1) (by lib_nat)]
  rw [hi_at K Z (3 + D) 1 (3 + D + 1 + 1) (by lib_nat)]
  rw [hi_at K Z (3 + D) 2 (3 + D + 1 + 2) (by lib_nat)]
  rw [hi_at K Z (3 + D) 3 (3 + D + 1 + 3) (by lib_nat)]

end VAlphaHd4

#print axioms VAlphaHd4.lo_at
#print axioms VAlphaHd4.hi_at
#print axioms VAlphaHd4.head_alpha
