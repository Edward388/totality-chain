/-
  T330 piece 3540. found/Pnp3540 -- chain 3, step c5d-14b: layer positivity from window 4's static layer data.
  GLStat E Gl (window 4, AccMajFinal) says every layer has k >= 1, n >= 1 and bounded gates; its second part is the
  positivity NPos of Pnp3539 (npos_of_glStat). With glStat_glOf the layer list glOf of the formula has NPos, so the
  head-layer positivity HdOk holds for its bound list (hdOk_glOf).
    * npos_of_glStat, hdOk_glOf.
  CIC dependence: none.
-/
import found.Pnp3539
namespace Found.Pnp3540
set_option autoImplicit false
open Found.Pnp3518 (HdOk)
open Found.Pnp3539 (NPos)

theorem npos_of_glStat (E : Nat) : forall Gl : LibAccTopMajC.GL, LibAccMajFinal.GLStat E Gl -> NPos Gl
  | [], _ => trivial
  | (_, _, _, _) :: Gl, ⟨⟨_, hn, _⟩, h⟩ => ⟨hn, npos_of_glStat E Gl h⟩

/-- **HdOk for the bound list of any layer list with window 4's static data.** -/
theorem hdOk_glOf (E D N : Nat) (Gl : LibAccTopMajC.GL) (h : LibAccMajFinal.GLStat E Gl) :
    HdOk (LibAccMajFinal.bdOf E Gl) D N Gl.length :=
  Found.Pnp3539.hdOk_bdOf E D N Gl (npos_of_glStat E Gl h)

end Found.Pnp3540

#print axioms Found.Pnp3540.npos_of_glStat
#print axioms Found.Pnp3540.hdOk_glOf
