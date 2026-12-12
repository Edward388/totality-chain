/-
  bsd/CongruentPoints479.lean — T39 goal G724: points for congruent curves in 94601–94800 with Tunnell A = 2B
  (n = 94605, 94655, 94681, 94686, 94709, 94710, 94731, 94737, 94754, 94765, 94783, 94785, 94795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints479
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (94605, false, 267393119, 164, 41377624046479),
   (94655, true, 2961841, 4, 4380562839),
   (94681, true, 6957888889709521, 69947, 579097370534422131135480),
   (94686, true, 2695842, 1, 4423577184),
   (94709, true, 201955151487582025, 733562, 87820110563743725252109635),
   (94710, true, 277365, 1, 137295675),
   (94731, true, 32871657, 2, 188453209581),
   (94737, true, 303130628329, 1785, 15304583136698108),
   (94754, true, 842402, 1, 768270624),
   (94765, false, 32656019, 885, 424146694074004),
   (94783, true, 162305383247569, 1395, 2067755126759292328372),
   (94785, true, 133225, 1, 34171300),
   (94795, true, 8725205, 1, 25771389000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints479

#print axioms CongruentPoints479.on_curve
#print axioms CongruentPoints479.indep
#print axioms CongruentPoints479.count
