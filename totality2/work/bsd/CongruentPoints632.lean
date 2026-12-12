/-
  bsd/CongruentPoints632.lean — T39 goal G821: points for congruent curves in 125201–125400 with Tunnell A = 2B
  (n = 125209, 125231, 125233, 125251, 125255, 125274, 125286, 125295, 125353, 125354, 125390, 125395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints632
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (125209, true, 48288601, 17, 222194830920),
   (125231, true, 8230299841, 167, 676098571837920),
   (125233, true, 79740239768987074225, 4460424, 711711854348589358234672668265),
   (125251, false, 1757007, 4, 1277603607),
   (125255, true, 14778049225, 306, 1092976222046275),
   (125274, true, 66439308, 23, 38643027228),
   (125286, true, 1300117, 3, 737966411),
   (125295, false, 2601, 1, 6388668),
   (125353, true, 26427379225, 439, 1741722160400040),
   (125354, true, 393164433, 56, 129547832007),
   (125390, false, 620010, 11, 11936711400),
   (125395, true, 97496940025, 722, 22587394379264325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints632

#print axioms CongruentPoints632.on_curve
#print axioms CongruentPoints632.indep
#print axioms CongruentPoints632.count
