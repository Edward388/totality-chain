/-
  ym/SUM2 — T45, G35b-2 (step B3): SU(2) pairs g = (a, b) as coefficient matrices toM2 g = (a, −b̄; b, ā) over the complex
  pairs CxRing: toM2 (g h) = comp (toM2 h) (toM2 g) and toM2 (h†) = conj (toM2 h)ᵀ. Lean 4 core only, no axioms.
-/
import ym.HomogT
import ym.Fischer

namespace SUM2

open YMChain CxPair Homog HomogT

variable {R : Type} (K : DetChain.CRing R)

abbrev CK := CxRing.ring K

def toM2 (g : SU R) : M2 (Cx R) := ⟨g.1, cneg K (cconj K g.2), g.2, cconj K g.1⟩

def conjM (A : M2 (Cx R)) : M2 (Cx R) := ⟨cconj K A.p1, cconj K A.q1, cconj K A.p2, cconj K A.q2⟩

theorem toM2_mul (g h : SU R) : toM2 K (smul K g h) = comp (CK K) (toM2 K h) (toM2 K g) := by
  show (⟨cadd K (cmul K g.1 h.1) (cneg K (cmul K g.2 (cconj K h.2))),
      cneg K (cconj K (cadd K (cmul K g.1 h.2) (cmul K g.2 (cconj K h.1)))),
      cadd K (cmul K g.1 h.2) (cmul K g.2 (cconj K h.1)),
      cconj K (cadd K (cmul K g.1 h.1) (cneg K (cmul K g.2 (cconj K h.2))))⟩ : M2 (Cx R)) =
    ⟨cadd K (cmul K h.1 g.1) (cmul K (cneg K (cconj K h.2)) g.2),
     cadd K (cmul K h.1 (cneg K (cconj K g.2))) (cmul K (cneg K (cconj K h.2)) (cconj K g.1)),
     cadd K (cmul K h.2 g.1) (cmul K (cconj K h.1) g.2),
     cadd K (cmul K h.2 (cneg K (cconj K g.2))) (cmul K (cconj K h.1) (cconj K g.1))⟩
  congr 1 <;> (dsimp only [cadd, cmul, cneg, cconj]; congr 1 <;> lib_ring)

theorem toM2_dag (h : SU R) : toM2 K (sdag K h) = conjM K (tr2 (toM2 K h)) := by
  unfold toM2 conjM tr2 sdag
  show (⟨_, _, _, _⟩ : M2 (Cx R)) = ⟨_, _, _, _⟩
  congr 1 <;> (dsimp only [cneg, cconj]; congr 1 <;> lib_ring)

end SUM2

#print axioms SUM2.toM2_mul
#print axioms SUM2.toM2_dag
