/-
  bsd/CongruentPoints280.lean — T39 goal G353: points for congruent curves in 54801–55000 with Tunnell A = 2B
  (n = 54805, 54834, 54839, 54866, 54881, 54887, 54901, 54943, 54969, 54994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints280
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (54805, false, 54756, 1, 542178),
   (54834, false, 467856, 5, 881362728),
   (54839, true, 2263931862508849, 187779, 56021952874574538022600),
   (54866, true, 94192, 1, 23497656),
   (54881, true, 894616773921025, 121072, 11705853882809793736065),
   (54887, true, 15679263687025, 14469, 42241552858359411920),
   (54901, true, 13889953, 6, 51240036617),
   (54943, true, 331632, 1, 188339340),
   (54969, true, 14326177, 16, 10167737329),
   (54994, false, 75732039, 70, 2250530553459)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints280

#print axioms CongruentPoints280.on_curve
#print axioms CongruentPoints280.indep
#print axioms CongruentPoints280.count
