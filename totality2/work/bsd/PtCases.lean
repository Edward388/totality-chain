/-
  bsd/PtCases.lean — BSD goal T39F-E1c-4 (every point is O or affine): a point [X : Y : Z] of E(K) is either
  proportional to O (Z = 0, bsd/PtZero) or proportional to [x : y : 1] with (x, y) on the affine curve
  (Z ≠ 0, bsd/AffPt).
    prop_refl   PropK v v
    pt_cases    the statement
  Lean 4 core plus bsd/PtZero, bsd/AffPt, bsd/PropScale. Proofs by hand.
-/
import bsd.PtZero
import bsd.AffPt
import bsd.PropScale

namespace PtCases
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

theorem prop_refl (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (v : List QP) : PropK g v v :=
  fun i j => kmul_comm g n hg hg1 (nthD v i []) (nthD v j [])

/-- **Every point of E(K) is O or comes from an affine point.** -/
theorem pt_cases (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (E : WCurve)
    (X Y Z : QP) (hP : PtE g E [X, Y, Z]) :
    PropK g [X, Y, Z] (OK g) ∨
      ∃ x y, KElt g x ∧ KElt g y ∧ evalK g (eqE E) [x, y, kone g] = [] ∧ PropK g [X, Y, Z] [x, y, kone g] := by
  match Z, hP with
  | [], hP => exact Or.inl (PtZero.pt_zero g n hg hg1 hnf E X Y hP)
  | z :: zs, hP =>
    have hZ : KElt g (z :: zs) := hP.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hP (fun h => nomatch h)
    refine Or.inr ⟨x, y, hx, hy, hev, ?_⟩
    have h := PropScale.prop_scale_l g n hg hg1 (z :: zs) [x, y, kone g] [x, y, kone g]
      (prop_refl g n hg hg1 [x, y, kone g])
    have e : [x, y, kone g].map (fun a => kmul g a (z :: zs)) = [X, Y, z :: zs] := by
      show [kmul g x (z :: zs), kmul g y (z :: zs), kmul g (kone g) (z :: zs)] = [X, Y, z :: zs]
      rw [ex, ey, kmul_comm g n hg hg1 x (z :: zs), kmul_comm g n hg hg1 y (z :: zs),
        kmul_comm g n hg hg1 (kone g) (z :: zs), kmul_one g n hg hg1 (z :: zs) hZ]
    rw [e] at h
    exact h

end PtCases

#print axioms PtCases.prop_refl
#print axioms PtCases.pt_cases
