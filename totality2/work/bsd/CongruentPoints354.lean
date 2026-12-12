/-
  bsd/CongruentPoints354.lean — T39 goal G489: points for congruent curves in 69601–69800 with Tunnell A = 2B
  (n = 69605, 69610, 69630, 69654, 69657, 69665, 69667, 69674, 69683, 69717, 69729, 69734, 69738, 69745, 69769, 69771, 69782, 69785, 69790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints354
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (69605, true, 3879421225, 58, 241189221028275),
   (69610, false, 32400, 1, 11089800),
   (69630, true, 247500, 1, 118156500),
   (69654, true, 62201022, 29, 164957110344),
   (69657, true, 80143, 1, 11220020),
   (69665, true, 15477290001771049, 457745, 640135785848205574236468),
   (69667, false, 52900, 1, 10426590),
   (69674, true, 3661218, 7, 2530467192),
   (69683, true, 199187793, 52, 911665304025),
   (69717, false, 5369348, 9, 4053141190),
   (69729, false, 69696, 1, 566280),
   (69734, true, 195790462, 39, 2302779912776),
   (69738, true, 1786284, 5, 519685452),
   (69745, true, 3553225, 7, 1833464100),
   (69769, true, 1159543, 1, 1246357728),
   (69771, true, 9601563, 11, 14171906988),
   (69782, true, 32902213, 3, 188694191555),
   (69785, true, 26223039665, 208, 4218196451762025),
   (69790, true, 13762106517120025, 41248, 1614400214201481910873725)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints354

#print axioms CongruentPoints354.on_curve
#print axioms CongruentPoints354.indep
#print axioms CongruentPoints354.count
