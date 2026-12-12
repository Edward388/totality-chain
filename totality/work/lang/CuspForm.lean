/-
  lang/CuspForm — rung L4e of the LGL statement assembled: cusp forms of level N on GL_n(A_F).
  φ : GL_n(A_F) → ℂ is a cusp form of level N if it is
      well defined on equal matrices, left GL_n(F)-invariant, right K(N)-invariant, smooth at the real places,
      of moderate growth, and cuspidal (all constant terms along standard maximal parabolics vanish).
    CuspForm F n N φ      the conjunction (AutForm, LevelK, AutForm2, Cusp)
  Lean 4 core plus lang/Cusp; definitions, no axioms.
-/
import lang.Cusp

namespace CuspForm

open NumField AdeleQ LevelK AutForm AutForm2 Cusp

/-- **φ is a cusp form of level N** on GL_n(A_F). -/
def CuspForm (F : NF) (n N : Nat) (φ : MatA → Cq) : Prop :=
  WellDef F n φ ∧ LeftInv F n φ ∧ RightInv CqEq F n N φ ∧ Smooth F n φ ∧ ModGrowth F n φ ∧ Cuspidal F n φ

end CuspForm

#print axioms CuspForm.CuspForm
