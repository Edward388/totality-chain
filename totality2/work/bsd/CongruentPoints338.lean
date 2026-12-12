/-
  bsd/CongruentPoints338.lean — T39 goal G440: points for congruent curves in 66401–66600 with Tunnell A = 2B
  (n = 66409, 66430, 66462, 66489, 66495, 66526, 66549, 66566, 66599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints338
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (66409, false, 3132927, 8, 5083579137),
   (66430, true, 68770, 1, 4664400),
   (66462, true, 2039334, 5, 1688568552),
   (66489, true, 138493479, 17, 1614072684960),
   (66495, true, 35729980, 19, 158194486450),
   (66526, true, 76044129121, 848, 16300551736522095),
   (66549, false, 61347, 1, 6388668),
   (66566, true, 500931295225, 188, 354537727778867955),
   (66599, true, 2007889, 5, 1590248088)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints338

#print axioms CongruentPoints338.on_curve
#print axioms CongruentPoints338.indep
#print axioms CongruentPoints338.count
