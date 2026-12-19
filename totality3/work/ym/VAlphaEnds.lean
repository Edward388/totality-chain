/-
  ym/VAlphaEnds — T45, G56e-4b5f (a), large L, W-pos single-ball route (a²x < 3), step W1:
  the reversed sequence G_j = Z^{|j−L|²} − Z^{|j−L−1|²} of VAlphaRev in closed form at the two ends
  read by the Boole head:
      dist_add_r   |(D + j) − j| = D
      dist_add_r1  |(D + j + 1) − j| = D + 1
      gr_lo        G_j at L = j + D:            Z^{D²} − Z^{(D+1)²}
      gr_hi        G at index i + L + 1:        Z^{(i+1)²} − Z^{i²}
  Lean 4 core only, no axioms.
-/
import ym.VAlphaRev

namespace VAlphaEnds

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem dist_add_r (D : Nat) : ∀ j, CgSplit.dist (D + j) j = D
  | 0 => by cases D <;> rfl
  | j + 1 => dist_add_r D j

theorem dist_add_r1 (D : Nat) : ∀ j, CgSplit.dist (D + j + 1) j = D + 1
  | 0 => rfl
  | j + 1 => dist_add_r1 D j

/-- the low end: G_j = Z^{D²} − Z^{(D+1)²} when L = j + D -/
theorem gr_lo (Z : R) (j D : Nat) :
    VAlphaRev.Gr K Z (j + D) j = K.add (pw K Z (D * D)) (K.neg (pw K Z ((D + 1) * (D + 1)))) := by
  show K.add (pw K Z (CgSplit.dist j (j + D) * CgSplit.dist j (j + D)))
      (K.neg (pw K Z (CgSplit.dist j (j + (D + 1)) * CgSplit.dist j (j + (D + 1))))) = _
  rw [HeatR.dist_add j D, HeatR.dist_add j (D + 1)]

/-- the high end: G at i + L + 1 is Z^{(i+1)²} − Z^{i²} -/
theorem gr_hi (Z : R) (L i : Nat) :
    VAlphaRev.Gr K Z L (i + L + 1) = K.add (pw K Z ((i + 1) * (i + 1))) (K.neg (pw K Z (i * i))) := by
  show K.add (pw K Z (CgSplit.dist (i + L + 1) L * CgSplit.dist (i + L + 1) L))
      (K.neg (pw K Z (CgSplit.dist (i + L) L * CgSplit.dist (i + L) L))) = _
  rw [dist_add_r1 i L, dist_add_r i L]

end VAlphaEnds

#print axioms VAlphaEnds.dist_add_r
#print axioms VAlphaEnds.dist_add_r1
#print axioms VAlphaEnds.gr_lo
#print axioms VAlphaEnds.gr_hi
