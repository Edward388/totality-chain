/-
  bsd/AffNz.lean — BSD goal T39F-E1c-4 -10 (a nonzero law value at two affine points): over K = Q[t]/(g), g
  irreducible, for two affine points of E one of the laws L6, L9 has a nonzero value at [x1, y1, 1, x2, y2, 1],
  given that L9 is nonzero on the diagonal (the open part: tangent case Z3 = 3 s^3, 2-torsion case to be
  computed). Cases: x1 differs from x2 (bsd/Z3Aff6.nz_aff_aff), the opposite point with s' = 2y1 + a1x1 + a3
  nonzero (bsd/Opp6.nz_opp), and the diagonal (bsd/YCases.y_cases; s' = 0 makes the opposite point equal).
    aff_nz    the statement, with the diagonal as a hypothesis
  Lean 4 core plus bsd/Z3Aff6, bsd/Opp6, bsd/YCases, bsd/AffUniq. Proofs by hand.
-/
import bsd.Z3Aff6
import bsd.Opp6
import bsd.YCases
import bsd.AffUniq
import bsd.LawTup9

namespace AffNz
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **One of the laws is nonzero at two affine points** (diagonal as a hypothesis). -/
theorem aff_nz (hnf : NF g) (E : WCurve)
    (hdiag : ∀ x y : Kt g, evalK g (eqE E) [x.1, y.1, kone g] = [] →
      NzK (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E]
        ([x, y, CRing.one KR, x, y, CRing.one KR].map Subtype.val)))
    (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = []) :
    ∃ tup : List IPoly, (tup = [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ∨
        tup = [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E]) ∧
      NzK (valAt g tup ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hd => exact ⟨_, Or.inl rfl, Z3Aff6.nz_aff_aff g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hd⟩
  | inl he =>
    subst x2
    cases YCases.y_cases g n hg hg1 hnf E x1 y1 y2 h1 h2 with
    | inl ey =>
      subst y2
      exact ⟨_, Or.inr rfl, hdiag x1 y1 h1⟩
    | inr eo =>
      cases AffUniq.nil_cases (CRing.add KR (CRing.add KR (CRing.add KR y1 y1)
          (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1)) (kofIntK g n hg hg1 E.a3)).1 with
      | inr hs =>
        subst y2
        exact ⟨_, Or.inl rfl, Opp6.nz_opp g n hg hg1 hnf E x1 y1 h1 hs⟩
      | inl hs0 =>
        have hz : CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
            (kofIntK g n hg hg1 E.a3) = CRing.zero KR := Subtype.ext hs0
        have ey : y2 = y1 := by
          rw [eo]
          calc CRing.add KR (CRing.add KR (CRing.neg KR y1) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1)))
                (CRing.neg KR (kofIntK g n hg hg1 E.a3))
              = CRing.add KR y1 (CRing.neg KR (CRing.add KR (CRing.add KR (CRing.add KR y1 y1)
                  (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1)) (kofIntK g n hg hg1 E.a3))) := by lib_ring
            _ = CRing.add KR y1 (CRing.neg KR (CRing.zero KR)) := by rw [hz]
            _ = y1 := by lib_ring
        rw [ey]
        exact ⟨_, Or.inr rfl, hdiag x1 y1 h1⟩

end

end AffNz

#print axioms AffNz.aff_nz
