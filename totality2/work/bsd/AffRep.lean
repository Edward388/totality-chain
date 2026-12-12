/-
  bsd/AffRep.lean — BSD goal T39F-E1c-4 (affine representatives): over K = ℚ[t]/(g), g irreducible, a canonical
  vector [X : Y : Z] with Z ≠ 0 is Z·[x : y : 1] for canonical x = Z⁻¹X, y = Z⁻¹Y (bsd/KInv.inv_ex), the form used
  by AddRelK (stmt/bsdf/Sha) and, with bsd/MapsScale, to move a cover's value to the affine representative.
    div_rep     Z ≠ 0, X canonical ⇒ ∃ x canonical, X = Z·x
    aff_rep     the statement for X and Y together
  Lean 4 core plus bsd/KInv. Proofs by hand.
-/
import bsd.KInv

namespace AffRep
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing KInv

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **Division by a nonzero Z.** -/
theorem div_rep (hnf : NF g) (Z X : QP) (hZ : KElt g Z) (hZn : Z ≠ []) (hX : KElt g X) :
    ∃ x, KElt g x ∧ X = kmul g Z x := by
  obtain ⟨b, hb⟩ := inv_ex g n hg hg1 hnf ⟨Z, hZ⟩ hZn
  have hb1 : kmul g b.1 Z = kone g := congrArg Subtype.val hb
  refine ⟨kmul g b.1 X, kmul_K g n hg hg1 b.1 X, ?_⟩
  rw [← kmul_assoc g n hg hg1 Z b.1 X, kmul_comm g n hg hg1 Z b.1, hb1, kmul_comm g n hg hg1 (kone g) X,
    kmul_one g n hg hg1 X hX]

include hg hg1 in
/-- **A point with Z ≠ 0 is Z·[x : y : 1].** -/
theorem aff_rep (hnf : NF g) (X Y Z : QP) (hX : KElt g X) (hY : KElt g Y) (hZ : KElt g Z) (hZn : Z ≠ []) :
    ∃ x y, KElt g x ∧ KElt g y ∧ X = kmul g Z x ∧ Y = kmul g Z y := by
  obtain ⟨x, hx, ex⟩ := div_rep g n hg hg1 hnf Z X hZ hZn hX
  obtain ⟨y, hy, ey⟩ := div_rep g n hg hg1 hnf Z Y hZ hZn hY
  exact ⟨x, y, hx, hy, ex, ey⟩

end

end AffRep

#print axioms AffRep.div_rep
#print axioms AffRep.aff_rep
