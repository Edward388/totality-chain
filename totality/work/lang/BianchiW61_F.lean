/-
  lang/BianchiW61_F — the triangular end of the column-operation certificate of BianchiW61 (certgen2.py): the final 187 × 187 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product -1080.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW61_1
import lang.ColCert3

namespace BianchiW61

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C188, C190, C192, C195, C198, C200, C202, C204, C207, C209, C212, C215, C218, C221, C223, C225, C227, C229, C231, C233, C235, C237, C239, C241, C243, C245, C247, C249, C251, C253, C255, C257, C259, C261, C234, C263, C265, C267, C269, C271, C273, C275, C277, C279, C281, C283, C286, C288, C290, C292, C295, C298, C300, C302, C304, C306, C308, C311, C313, C315, C317, C320, C322, C324, C328, C331, C334, C337, C341, C344, C347, C350, C352, C355, C359, C362, C364, C368, C372, C374, C378, C380, C382, C385, C388, C391, C393, C396, C401, C403, C405, C409, C412, C415, C419, C422, C426, C429, C432, C434, C437, C442, C445, C451, C457, C463, C467, C472, C475, C480, C483, C486, C491, C497, C502, C505, C508, C511, C512, C515, C518, C291, C523, C528, C534, C542, C547, C552, C555, C561, C564, C567, C569, C571, C573, C578, C583, C588, C591, C596, C598, C603, C609, C615, C618, C620, C616, C625, C629, C632, C634, C636, C638, C643, C646, C650, C654, C657, C663, C669, C672, C678, C681, C684, C687, C690, C693, C697, C647, C701, C706, C710, C715, C717, C719, C721, C723, C727, C730, C733, C731, C736, C735, C738]

theorem FS : (S552 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 187 S552 = (-1080 : Int) :=
  (congrArg (det LibInt.intR 187) FS).trans
    ((det_tri LibInt.intR 187 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 187 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 187 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = -1080 ≠ 0. -/
theorem det_minor : det LibInt.intR 187 S0 = (-1080 : Int) := (t552).trans final

theorem det_ne : det LibInt.intR 187 S0 ≠ 0 := fun h => Int.noConfusion (det_minor.symm.trans h)

end BianchiW61

#print axioms BianchiW61.FS
#print axioms BianchiW61.final
#print axioms BianchiW61.det_minor
#print axioms BianchiW61.det_ne
