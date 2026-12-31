/-
  lang/BianchiW79_F — the triangular end of the column-operation certificate of BianchiW79 (certgen2.py): the final 241 × 241 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 351.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiW79_2
import lang.ColCert3

namespace BianchiW79

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C242, C244, C246, C249, C252, C254, C256, C258, C261, C263, C266, C269, C272, C275, C277, C279, C281, C283, C285, C287, C289, C291, C293, C295, C297, C299, C301, C303, C305, C307, C309, C311, C313, C315, C37, C317, C319, C321, C323, C325, C327, C329, C331, C333, C335, C337, C339, C342, C344, C346, C348, C351, C353, C355, C357, C359, C361, C364, C366, C368, C370, C372, C374, C376, C379, C381, C383, C386, C390, C394, C397, C399, C402, C404, C408, C412, C417, C424, C430, C434, C436, C441, C443, C445, C447, C451, C454, C456, C459, C464, C466, C468, C473, C478, C484, C490, C497, C503, C508, C513, C517, C521, C526, C532, C537, C539, C544, C549, C554, C559, C562, C566, C571, C577, C580, C584, C590, C598, C498, C605, C608, C611, C613, C616, C619, C622, C630, C638, C643, C646, C650, C652, C657, C663, C667, C676, C681, C686, C689, C691, C699, C707, C710, C713, C715, C717, C533, C723, C726, C730, C732, C735, C739, C744, C750, C752, C757, C631, C761, C766, C769, C772, C775, C782, C788, C793, C796, C803, C809, C813, C816, C820, C827, C830, C835, C845, C853, C856, C859, C864, C870, C771, C876, C878, C881, C888, C897, C902, C904, C907, C910, C916, C921, C925, C932, C935, C939, C942, C945, C950, C953, C956, C958, C961, C967, C972, C980, C984, C987, C992, C996, C999, C1002, C1005, C1009, C1012, C1017, C1020, C1023, C1027, C1033, C1010, C1040, C1041, C1021, C1053, C1059, C1063, C1067, C1070, C1075, C1078, C1081, C1083, C1086, C1087, C1091, C1092]

theorem FS : (S852 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 241 S852 = (351 : Int) :=
  (congrArg (det LibInt.intR 241) FS).trans
    ((det_tri LibInt.intR 241 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 241 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 241 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 351 ≠ 0. -/
theorem det_minor : det LibInt.intR 241 S0 = (351 : Int) := (t852).trans final

theorem det_ne : det LibInt.intR 241 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiW79

#print axioms BianchiW79.FS
#print axioms BianchiW79.final
#print axioms BianchiW79.det_minor
#print axioms BianchiW79.det_ne
