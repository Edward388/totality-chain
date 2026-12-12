/-
  bsd/CongruentPoints247.lean — T39 goal G318: points for congruent curves in 48201–48400 with Tunnell A = 2B
  (n = 48202, 48205, 48230, 48246, 48282, 48290, 48323, 48327, 48329, 48345, 48365, 48377, 48391, 48399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints247
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (48202, true, 6429698, 7, 15163831320),
   (48205, true, 53045, 1, 5098500),
   (48230, true, 56793100, 33, 162830131100),
   (48246, false, 371522, 11, 3551057272),
   (48282, true, 262829424, 25, 4232817049032),
   (48290, true, 48510, 1, 1016400),
   (48323, false, 13475, 1, 5386920),
   (48327, true, 129261096183025, 14453, 1465120220918293292320),
   (48329, true, 75344911, 3, 653993827480),
   (48345, true, 75547120, 39, 150622070500),
   (48365, true, 81685, 1, 18813900),
   (48377, true, 1559065225, 167, 30848402674440),
   (48391, false, 291320064, 139, 15163617314160),
   (48399, true, 311029236712441, 73871, 2897102549155667168420)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints247

#print axioms CongruentPoints247.on_curve
#print axioms CongruentPoints247.indep
#print axioms CongruentPoints247.count
