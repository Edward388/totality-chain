/-
  T153 ((infinity,1)-categories), part 47. found/IC47 — presheaves of
  spaces: for every simplicial set C (simplices in universe w+1), the
  simplicial set P(C) = Fun(C^op, S) of presheaves of spaces on C is a
  quasi-category (IC31 function complexes, IC32 opposites, IC46 S), inside
  the classical point at both universe levels.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC46

namespace Found

namespace IC

open Simp

universe w

/-- presheaves of spaces on C -/
def PshS (C : SSet.{w + 1}) : SSet.{w + 1} := FunS (Op C) SpS.{w}

/-- P(C) is a quasi-category -/
theorem psh_quasi (Kw : ClW.{w}) (Kw' : ClW.{w + 1}) (Kc : CP.Classical') (C : SSet.{w + 1}) :
    Quasi (PshS.{w} C) :=
  fun_quasi Kw' Kc (sp_quasi Kw Kc)

/-- diagrams in S indexed by any simplicial set form a quasi-category -/
theorem diag_quasi (Kw : ClW.{w}) (Kw' : ClW.{w + 1}) (Kc : CP.Classical') (K : SSet.{w + 1}) :
    Quasi (FunS K SpS.{w}) :=
  fun_quasi Kw' Kc (sp_quasi Kw Kc)

/-- the opposite of a quasi-category of presheaves is a quasi-category -/
theorem psh_op_quasi (Kw : ClW.{w}) (Kw' : ClW.{w + 1}) (Kc : CP.Classical') (C : SSet.{w + 1}) :
    Quasi (Op (PshS.{w} C)) :=
  op_quasi (psh_quasi Kw Kw' Kc C)

end IC

end Found

#print axioms Found.IC.PshS
#print axioms Found.IC.psh_quasi
#print axioms Found.IC.diag_quasi
#print axioms Found.IC.psh_op_quasi
