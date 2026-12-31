/-
  lang/BianchiW73_F — the triangular end of the column-operation certificate of BianchiW73 (certgen2.py): the final 222 × 222 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 648.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW73_1
import lang.ColCert3

namespace BianchiW73

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C223, C225, C227, C230, C233, C235, C237, C239, C242, C244, C247, C250, C253, C256, C258, C260, C262, C264, C266, C268, C270, C272, C274, C276, C278, C280, C282, C284, C286, C288, C290, C292, C294, C296, C298, C300, C302, C304, C306, C308, C310, C312, C314, C316, C318, C320, C322, C324, C326, C328, C330, C333, C335, C337, C339, C341, C343, C346, C348, C350, C352, C354, C356, C358, C361, C363, C365, C368, C372, C375, C378, C380, C382, C384, C389, C394, C399, C403, C406, C410, C412, C416, C419, C421, C423, C426, C430, C432, C434, C437, C439, C441, C446, C449, C454, C457, C461, C469, C478, C481, C484, C104, C496, C500, C505, C508, C514, C518, C530, C541, C544, C546, C552, C556, C558, C568, C571, C577, C581, C593, C597, C600, C602, C605, C608, C610, C613, C615, C618, C620, C482, C626, C634, C641, C644, C651, C655, C657, C660, C664, C667, C669, C671, C673, C676, C682, C685, C688, C691, C694, C697, C700, C703, C706, C709, C712, C716, C720, C725, C729, C734, C582, C739, C741, C746, C750, C755, C759, C765, C767, C774, C777, C782, C784, C788, C792, C795, C798, C800, C802, C804, C807, C809, C813, C815, C820, C823, C827, C832, C836, C841, C837, C845, C848, C854, C857, C861, C866, C869, C871, C875, C877, C881, C884, C886, C890, C892, C894, C891, C878, C901, C903, C905, C908, C911, C909, C912, C914, C915]

theorem FS : (S694 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 222 S694 = (648 : Int) :=
  (congrArg (det LibInt.intR 222) FS).trans
    ((det_tri LibInt.intR 222 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 222 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 222 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 648 ≠ 0. -/
theorem det_minor : det LibInt.intR 222 S0 = (648 : Int) := (t694).trans final

theorem det_ne : det LibInt.intR 222 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW73

#print axioms BianchiW73.FS
#print axioms BianchiW73.final
#print axioms BianchiW73.det_minor
#print axioms BianchiW73.det_ne
