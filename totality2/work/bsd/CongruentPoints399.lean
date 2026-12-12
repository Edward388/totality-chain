/-
  bsd/CongruentPoints399.lean — T39 goal G607: points for congruent curves in 78601–78800 with Tunnell A = 2B
  (n = 78630, 78631, 78657, 78670, 78671, 78683, 78689, 78706, 78715, 78735, 78767, 78791, 78793), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints399
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (78630, true, 14062910959251025, 296296, 1452939947135216757796825),
   (78631, false, 27793967, 24, 188529152743),
   (78657, true, 2170332, 1, 3195242730),
   (78670, false, 343220, 3, 362804500),
   (78671, true, 11401434313201, 4113, 38234921461440080120),
   (78683, false, 15014854525, 863, 6940931722955340),
   (78689, false, 2446096, 545, 36554746551708),
   (78706, true, 9725324, 11, 6147794100),
   (78715, false, 78400, 1, 1969800),
   (78735, true, 36086533815, 193, 6832485723185100),
   (78767, true, 177848601841, 145, 74999238484502736),
   (78791, true, 3234083161, 127, 169124909693880),
   (78793, true, 883025, 2, 775119345)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints399

#print axioms CongruentPoints399.on_curve
#print axioms CongruentPoints399.indep
#print axioms CongruentPoints399.count
