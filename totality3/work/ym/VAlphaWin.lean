/-
  ym/VAlphaWin — T45, W-pos single-ball route (W2): the fifth differences of F(k) = Z^(|k − (L+1)|²) on windows
  that do not cross k = L + 1 are fifth differences of h(d) = Z^(d²):
      D5h d          Σ_m (−1)^(5−m) C(5,m) Z^((d+m)²)
      win_fw         Δ⁵F at k = d + (L+1)              =  D5h d
      win_bw         Δ⁵F at k with L + 1 = k + 5 + c   = −D5h c
  Lean 4 core only, no axioms.
-/
import ym.VDelta5
import ym.VAlphaEnds
import ym.HeatR

namespace VAlphaWin

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- Δ⁵ of Z^(d²) at d -/
def D5h (Z : R) (d : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (cN K 1) (pw K Z (d * d)))) (K.mul (cN K 5) (pw K Z ((d + 1) * (d + 1))))) (K.neg (K.mul (cN K 10) (pw K Z ((d + 2) * (d + 2)))))) (K.mul (cN K 10) (pw K Z ((d + 3) * (d + 3))))) (K.neg (K.mul (cN K 5) (pw K Z ((d + 4) * (d + 4)))))) (K.mul (cN K 1) (pw K Z ((d + 5) * (d + 5)))))

theorem fw0 (Z : R) (L d : Nat) : VDelta5.Fd K Z L (d + (L + 1)) = pw K Z (d * d) := by
  unfold VDelta5.Fd
  rw [VAlphaEnds.dist_add_r d (L + 1)]

theorem fw (Z : R) (L d m : Nat) : VDelta5.Fd K Z L (d + (L + 1) + m) = pw K Z ((d + m) * (d + m)) := by
  unfold VDelta5.Fd
  rw [show d + (L + 1) + m = (d + m) + (L + 1) by lib_nat, VAlphaEnds.dist_add_r (d + m) (L + 1)]

theorem bw0 (Z : R) (L i e : Nat) (h : L + 1 = i + e) : VDelta5.Fd K Z L i = pw K Z (e * e) := by
  unfold VDelta5.Fd
  rw [h, HeatR.dist_add i e]

theorem bw (Z : R) (L i m e : Nat) (h : L + 1 = i + m + e) : VDelta5.Fd K Z L (i + m) = pw K Z (e * e) := by
  unfold VDelta5.Fd
  rw [h, HeatR.dist_add (i + m) e]

set_option maxRecDepth 10000 in
/-- **forward window** -/
theorem win_fw (Z : R) (L d : Nat) : BooleAlt.dltK K (VDelta5.Fd K Z L) 5 (d + (L + 1)) = D5h K Z d := by
  rw [VDelta5.d5_eq K (VDelta5.Fd K Z L) (d + (L + 1))]
  rw [fw0 K Z L d]
  rw [fw K Z L d 1]
  rw [fw K Z L d 2]
  rw [fw K Z L d 3]
  rw [fw K Z L d 4]
  rw [fw K Z L d 5]
  rfl

set_option maxRecDepth 10000 in
/-- **backward window** -/
theorem win_bw (Z : R) (L i c : Nat) (hL : L + 1 = i + 5 + c) :
    BooleAlt.dltK K (VDelta5.Fd K Z L) 5 i = K.neg (D5h K Z c) := by
  rw [VDelta5.d5_eq K (VDelta5.Fd K Z L) i]
  rw [bw0 K Z L i (c + 5) (by rw [hL] <;> lib_nat)]
  rw [bw K Z L i 1 (c + 4) (by rw [hL] <;> lib_nat)]
  rw [bw K Z L i 2 (c + 3) (by rw [hL] <;> lib_nat)]
  rw [bw K Z L i 3 (c + 2) (by rw [hL] <;> lib_nat)]
  rw [bw K Z L i 4 (c + 1) (by rw [hL] <;> lib_nat)]
  rw [bw K Z L i 5 c (by rw [hL] <;> lib_nat)]
  unfold D5h
  generalize pw K Z (c * c) = h0
  generalize pw K Z ((c + 1) * (c + 1)) = h1
  generalize pw K Z ((c + 2) * (c + 2)) = h2
  generalize pw K Z ((c + 3) * (c + 3)) = h3
  generalize pw K Z ((c + 4) * (c + 4)) = h4
  generalize pw K Z ((c + 5) * (c + 5)) = h5
  unfold SU2Char.cN
  ring_z

end VAlphaWin

#print axioms VAlphaWin.fw0
#print axioms VAlphaWin.fw
#print axioms VAlphaWin.bw0
#print axioms VAlphaWin.bw
#print axioms VAlphaWin.win_fw
#print axioms VAlphaWin.win_bw
