/-
  ym/VAlphaRev — T45, G56e-4b5f (a), large L: α_L as an alternating sum of the reversed sequence
  G_j = Z^{|j−L|²} − Z^{|j−L−1|²} (= H_{L−j} for j ≤ L, and the same formula continued smoothly past j = L,
  without truncated subtraction; the Boole head reads G past the end).
      alpha_rev   α_L = Alt_{L+1}(G)
  Lean 4 core only, no axioms.
-/
import ym.VAlphaAlt
import ym.VAltF
import ym.HeatR

namespace VAlphaRev

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- the reversed sequence G_j = Z^{|j−L|²} − Z^{|j−(L+1)|²} -/
def Gr (Z : R) (L j : Nat) : R :=
  K.add (pw K Z (CgSplit.dist j L * CgSplit.dist j L)) (K.neg (pw K Z (CgSplit.dist j (L + 1) * CgSplit.dist j (L + 1))))

theorem alpha_rev (Z : R) (L : Nat) :
    VXL.alphaL K Z L = BooleAlt.alt K (Gr K Z L) (L + 1) := by
  rw [VAlphaAlt.alpha_H K Z L]
  apply VAltF.alt_rev K (VAlphaAlt.H K Z) (Gr K Z L) L
  intro i j hij
  show VAlphaAlt.H K Z i = K.add (pw K Z (CgSplit.dist j L * CgSplit.dist j L))
    (K.neg (pw K Z (CgSplit.dist j (L + 1) * CgSplit.dist j (L + 1))))
  rw [← hij, show i + j = j + i by lib_nat, show j + i + 1 = j + (i + 1) by lib_nat,
    HeatR.dist_add j i, HeatR.dist_add j (i + 1)]
  all_goals rfl

end VAlphaRev

#print axioms VAlphaRev.alpha_rev
