/-
  bsd/CongruentPoints677.lean — T39 goal G839: points for congruent curves in 134201–134400 with Tunnell A = 2B
  (n = 134241, 134246, 134249, 134274, 134277, 134297, 134335, 134386), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints677
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (134241, true, 4499018545921, 437, 9542663827387980380),
   (134246, true, 207088, 1, 71755992),
   (134249, true, 3433609, 4, 4963770075),
   (134274, true, 347778, 1, 189191232),
   (134277, false, 43923, 1, 26593380),
   (134297, true, 17682025, 7, 69012022680),
   (134335, true, 1311025, 3, 580537900),
   (134386, false, 2494863, 8, 13000823031)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints677

#print axioms CongruentPoints677.on_curve
#print axioms CongruentPoints677.indep
#print axioms CongruentPoints677.count
