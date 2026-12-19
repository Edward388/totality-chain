/-
  ym/VD5Split — T45, W-pos single-ball route (W2a): the fifth difference D5h d of h(d) = Z^(d²) factored
  through Z^(d²) and u = Z^(2d):
      R5           R5(Z, d) = −1 + 5·u·Z − 10·u²·Z⁴ + 10·u³·Z⁹ − 5·u⁴·Z¹⁶ + u⁵·Z²⁵,   u = Z^(2d)
      d5_split     D5h Z d = Z^(d²) · R5(Z, d)
  Lean 4 core only, no axioms.
-/
import ym.VAlphaWin
import ym.VAlphaHdP
import ym.RingZ

namespace VD5Split

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- the polynomial R5(u, Z), u = Z^(2d) -/
def R5 (Z : R) (d : Nat) : R :=
  K.add (K.add (K.add (K.add (K.add (K.neg K.one)
    (K.mul (cN K 5) (K.mul (pw K (pw K Z (2 * d)) 1) (pw K Z (1 * 1)))))
    (K.neg (K.mul (cN K 10) (K.mul (pw K (pw K Z (2 * d)) 2) (pw K Z (2 * 2))))))
    (K.mul (cN K 10) (K.mul (pw K (pw K Z (2 * d)) 3) (pw K Z (3 * 3)))))
    (K.neg (K.mul (cN K 5) (K.mul (pw K (pw K Z (2 * d)) 4) (pw K Z (4 * 4))))))
    (K.mul (pw K (pw K Z (2 * d)) 5) (pw K Z (5 * 5)))

/-- **D5h d = Z^(d²)·R5(Z, d)** -/
theorem d5_split (Z : R) (d : Nat) : VAlphaWin.D5h K Z d = K.mul (pw K Z (d * d)) (R5 K Z d) := by
  unfold VAlphaWin.D5h
  rw [VAlphaHdP.sq_at K Z d 1 (d + 1) (by lib_nat)]
  rw [VAlphaHdP.sq_at K Z d 2 (d + 2) (by lib_nat)]
  rw [VAlphaHdP.sq_at K Z d 3 (d + 3) (by lib_nat)]
  rw [VAlphaHdP.sq_at K Z d 4 (d + 4) (by lib_nat)]
  rw [VAlphaHdP.sq_at K Z d 5 (d + 5) (by lib_nat)]
  unfold R5
  generalize pw K Z (d * d) = q
  generalize pw K (pw K Z (2 * d)) 1 = u1
  generalize pw K Z (1 * 1) = z1
  generalize pw K (pw K Z (2 * d)) 2 = u2
  generalize pw K Z (2 * 2) = z2
  generalize pw K (pw K Z (2 * d)) 3 = u3
  generalize pw K Z (3 * 3) = z3
  generalize pw K (pw K Z (2 * d)) 4 = u4
  generalize pw K Z (4 * 4) = z4
  generalize pw K (pw K Z (2 * d)) 5 = u5
  generalize pw K Z (5 * 5) = z5
  unfold SU2Char.cN
  ring_z

end VD5Split

#print axioms VD5Split.d5_split
