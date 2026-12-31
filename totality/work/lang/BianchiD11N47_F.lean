/-
  lang/BianchiD11N47_F — the triangular end of the column-operation certificate of BianchiD11N47 (certgen2.py): the final 94 × 94 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 115.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiD11N47_2
import lang.ColCert3

namespace BianchiD11N47

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C95, C94, C111, C125, C128, C7, C136, C138, C141, C151, C159, C163, C166, C15, C176, C183, C188, C196, C199, C206, C216, C224, C230, C233, C235, C240, C242, C256, C269, C284, C287, C289, C294, C296, C299, C301, C323, C331, C338, C359, C373, C376, C361, C378, C402, C425, C403, C362, C427, C482, C496, C511, C528, C541, C544, C548, C575, C579, C551, C581, C618, C623, C636, C619, C638, C672, C691, C640, C726, C740, C757, C758, C779, C793, C807, C822, C833, C836, C848, C862, C884, C901, C917, C935, C957, C965, C972, C978, C982, C986, C989, C990]

theorem FS : (S897 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 94 S897 = (115 : Int) :=
  (congrArg (det LibInt.intR 94) FS).trans
    ((det_tri LibInt.intR 94 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 94 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 94 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 115 ≠ 0. -/
theorem det_minor : det LibInt.intR 94 S0 = (115 : Int) := (t897).trans final

theorem det_ne : det LibInt.intR 94 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiD11N47

#print axioms BianchiD11N47.FS
#print axioms BianchiD11N47.final
#print axioms BianchiD11N47.det_minor
#print axioms BianchiD11N47.det_ne
