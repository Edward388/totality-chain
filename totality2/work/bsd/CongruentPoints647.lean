/-
  bsd/CongruentPoints647.lean — T39 goal G835: points for congruent curves in 128201–128400 with Tunnell A = 2B
  (n = 128238, 128249, 128263, 128310, 128318, 128334, 128338, 128345, 128369, 128370, 128390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints647
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (128238, false, 5910003, 37, 426547899855),
   (128249, true, 29230398961, 400, 3559081797931959),
   (128263, true, 6375625, 7, 2706335400),
   (128310, true, 158860, 1, 37332100),
   (128318, false, 25198883, 41, 1075380167895),
   (128334, true, 129213, 1, 5408487),
   (128338, true, 263538, 1, 118163760),
   (128345, true, 226473920, 23, 3251457760200),
   (128369, true, 42504113, 17, 135237251688),
   (128370, true, 3783025, 2, 7289889175),
   (128390, true, 6308862945025, 3266, 15468395194707216225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints647

#print axioms CongruentPoints647.on_curve
#print axioms CongruentPoints647.indep
#print axioms CongruentPoints647.count
