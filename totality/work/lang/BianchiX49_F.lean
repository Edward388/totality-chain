/-
  lang/BianchiX49_F — the triangular end of the column-operation certificate of BianchiX49 (certgen2.py): the final 151 × 151 matrix is
  lower triangular, checked on its list columns in O(n²) (ColCert3), with diagonal product 384.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.BianchiX49_1
import lang.ColCert3

namespace BianchiX49

open DetChain DetN DetTri

set_option maxRecDepth 100000

/-- the final columns as lists. -/
def FL : List (List Int) := [C0, C1, C2, C151, C153, C156, C159, C161, C163, C165, C167, C169, C173, C179, C182, C185, C188, C192, C198, C203, C209, C204, C220, C224, C229, C230, C231, C251, C258, C263, C265, C271, C274, C281, C285, C289, C292, C296, C301, C303, C305, C307, C309, C315, C317, C319, C322, C325, C328, C334, C339, C346, C349, C357, C362, C367, C373, C381, C383, C386, C390, C394, C397, C404, C407, C65, C410, C414, C422, C425, C432, C440, C451, C454, C466, C470, C479, C483, C486, C492, C494, C497, C500, C506, C509, C511, C519, C523, C526, C529, C456, C538, C542, C545, C550, C553, C556, C558, C561, C564, C569, C574, C581, C588, C582, C593, C596, C601, C607, C609, C617, C627, C630, C635, C640, C647, C651, C658, C667, C670, C675, C680, C692, C695, C700, C706, C711, C713, C717, C720, C724, C726, C733, C725, C742, C749, C755, C761, C766, C770, C762, C775, C781, C777, C783, C785, C787, C790, C784, C791, C788]

theorem FS : (S641 : List (Nat → Int)) = FL.map (ColCert.gd LibInt.intR) := rfl

set_option maxHeartbeats 0 in
theorem final : det LibInt.intR 151 S641 = (384 : Int) :=
  (congrArg (det LibInt.intR 151) FS).trans
    ((det_tri LibInt.intR 151 (FL.map (ColCert.gd LibInt.intR)) rfl (ColCert3.triL_of LibInt.intR (fun a b => decide (a = b)) (fun _ _ h => of_decide_eq_true h) 151 FL rfl)).trans
      ((ColCert3.dg_list LibInt.intR 151 FL).trans rfl))

/-- **a maximal nonsingular minor**: det = 384 ≠ 0. -/
theorem det_minor : det LibInt.intR 151 S0 = (384 : Int) := (t641).trans final

theorem det_ne : det LibInt.intR 151 S0 ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj (det_minor.symm.trans h))

end BianchiX49

#print axioms BianchiX49.FS
#print axioms BianchiX49.final
#print axioms BianchiX49.det_minor
#print axioms BianchiX49.det_ne
