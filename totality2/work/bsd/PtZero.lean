/-
  bsd/PtZero.lean — BSD goal T39F-E1c-4 (the case Z = 0, closed): a point [X : Y : 0] of E(K) (PtE of
  stmt/bsdf/Sha) is proportional to O = [0 : 1 : 0] (bsd/ZeroZ.z0_x gives X = 0, bsd/PropO.prop_O).
    pt_zero     the statement
  Lean 4 core plus bsd/ZeroZ, bsd/PropO. Proofs by hand.
-/
import bsd.ZeroZ
import bsd.PropO

namespace PtZero
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

/-- **A point of E(K) with Z = 0 is O.** -/
theorem pt_zero (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (E : WCurve)
    (X Y : QP) (hP : PtE g E [X, Y, []]) : PropK g [X, Y, []] (OK g) := by
  have hX : KElt g X := hP.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hP.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  have hev : evalK g (eqE E) [X, Y, []] = [] := hP.2 (eqE E) (List.Mem.head _)
  have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
  rw [h0]
  exact PropO.prop_O g n hg hg1 Y

end PtZero

#print axioms PtZero.pt_zero
