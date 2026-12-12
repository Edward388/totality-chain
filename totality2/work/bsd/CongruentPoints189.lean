/-
  bsd/CongruentPoints189.lean — T39 goal G253: points for congruent curves in 36601–36800 with Tunnell A = 2B
  (n = 36605, 36610, 36631, 36642, 36661, 36665, 36686, 36707, 36719, 36726, 36735, 36743, 36751, 36766, 36777, 36789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints189
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (36605, true, 286455625, 62, 4223037736125),
   (36610, false, 5915, 3, 25336675),
   (36631, false, 7056, 1, 3019380),
   (36642, true, 144150, 1, 52931880),
   (36661, true, 14358832383025, 1668, 54408622538578349015),
   (36665, false, 3025, 1, 2009700),
   (36686, true, 89557, 1, 24449061),
   (36707, false, 18163475, 23, 29263520880),
   (36719, true, 239948737, 23, 3704674032696),
   (36726, true, 46818, 1, 6282792),
   (36735, false, 219615, 17, 4974116400),
   (36743, true, 16408567461001, 6130, 66231268157166878499),
   (36751, false, 9801, 1, 3506580),
   (36766, true, 67518, 1, 14714832),
   (36777, true, 42025, 1, 4168880),
   (36789, true, 3905643, 1, 7718262552)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints189

#print axioms CongruentPoints189.on_curve
#print axioms CongruentPoints189.indep
#print axioms CongruentPoints189.count
