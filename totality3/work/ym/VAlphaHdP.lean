/-
  ym/VAlphaHdP — T45, G56e-4b5f (a), W-pos single-ball route, step W1: the Boole-4 head of α_L (L = 3 + D) factored
  through Q = Z^(D²) and u = Z^(2D):
      sq_split     Z^((k+D)²) = Z^(D²)·(Z^(2D))^k·Z^(k²)
      head_p       head_4(G, L + 1) = Q·P(u, Z) − (−1)^(L+1)·F(Z),
                   P = −1 + 6·u·Z − 16·u²·Z⁴ + 26·u³·Z⁹ − 15·u⁴·Z¹⁶,   F the fixed far-end sum of VAlphaHd4.head_alpha
  Lean 4 core only, no axioms.
-/
import ym.VAlphaHd4
import ym.VQLow

namespace VAlphaHdP

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem sq_split (Z : R) (D k : Nat) :
    pw K Z ((k + D) * (k + D)) = K.mul (pw K Z (D * D)) (K.mul (pw K (pw K Z (2 * D)) k) (pw K Z (k * k))) := by
  rw [show (k + D) * (k + D) = D * D + (2 * D * k + k * k) by lib_nat, VQLow.pw_add K Z (D * D),
    VQLow.pw_add K Z (2 * D * k), ← VQLow.pw_pow K Z (2 * D) k]

theorem sq_at (Z : R) (D k e : Nat) (h : e = k + D) :
    pw K Z (e * e) = K.mul (pw K Z (D * D)) (K.mul (pw K (pw K Z (2 * D)) k) (pw K Z (k * k))) := by
  subst h; exact sq_split K Z D k

/-- the polynomial P(u, Z) of the α head -/
def P (Z : R) (D : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.neg K.one) (K.mul (cN K 6) (K.mul (pw K (pw K Z (2 * D)) 1) (pw K Z (1 * 1))))) (K.neg (K.mul (cN K 16) (K.mul (pw K (pw K Z (2 * D)) 2) (pw K Z (2 * 2)))))) (K.mul (cN K 26) (K.mul (pw K (pw K Z (2 * D)) 3) (pw K Z (3 * 3))))) (K.neg (K.mul (cN K 15) (K.mul (pw K (pw K Z (2 * D)) 4) (pw K Z (4 * 4))))))

/-- the far-end sum F(Z) -/
def F (Z : R) : R :=
  (K.add (K.add (K.add (K.mul (cN K 15) (K.add (pw K Z ((0 + 1) * (0 + 1))) (K.neg (pw K Z (0 * 0))))) (K.neg (K.mul (cN K 11) (K.add (pw K Z ((1 + 1) * (1 + 1))) (K.neg (pw K Z (1 * 1))))))) (K.mul (cN K 5) (K.add (pw K Z ((2 + 1) * (2 + 1))) (K.neg (pw K Z (2 * 2)))))) (K.neg (K.mul (cN K 1) (K.add (pw K Z ((3 + 1) * (3 + 1))) (K.neg (pw K Z (3 * 3)))))))

/-- **the α head through Q = Z^(D²)** -/
theorem head_p (Z : R) (D : Nat) :
    BooleAlt.head K (VAlphaRev.Gr K Z (3 + D)) (3 + D + 1) 4 =
      K.add (K.mul (pw K Z (D * D)) (P K Z D)) (K.neg (K.mul (AltSplit.sgn K (3 + D + 1)) (F K Z))) := by
  rw [VAlphaHd4.head_alpha K Z D]
  rw [sq_at K Z D 1 (D + 1) (by lib_nat)]
  rw [sq_at K Z D 1 (1 + D) (by lib_nat)]
  rw [sq_at K Z D 2 (1 + D + 1) (by lib_nat)]
  rw [sq_at K Z D 2 (2 + D) (by lib_nat)]
  rw [sq_at K Z D 3 (2 + D + 1) (by lib_nat)]
  rw [sq_at K Z D 3 (3 + D) (by lib_nat)]
  rw [sq_at K Z D 4 (3 + D + 1) (by lib_nat)]
  unfold P F
  generalize pw K Z (D * D) = q
  generalize AltSplit.sgn K (3 + D + 1) = sg
  generalize pw K (pw K Z (2 * D)) 1 = u1
  generalize pw K Z (1 * 1) = z1
  generalize pw K (pw K Z (2 * D)) 2 = u2
  generalize pw K Z (2 * 2) = z2
  generalize pw K (pw K Z (2 * D)) 3 = u3
  generalize pw K Z (3 * 3) = z3
  generalize pw K (pw K Z (2 * D)) 4 = u4
  generalize pw K Z (4 * 4) = z4
  unfold SU2Char.cN
  ring_z

end VAlphaHdP

#print axioms VAlphaHdP.sq_split
#print axioms VAlphaHdP.sq_at
#print axioms VAlphaHdP.head_p
