/-
  bsd/CongruentPoints1077.lean — T39 goal G893: points for congruent curves in 214201–214400 with Tunnell A = 2B
  (n = 214207, 214214, 214217, 214251, 214266, 214305, 214319, 214341, 214346, 214377, 214385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1077
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (214207, true, 105605775, 7, 1079880706080),
   (214214, true, 218750, 1, 20727000),
   (214217, true, 20585536486467652921, 2544060, 93187147686828684713056051219),
   (214251, true, 371057631025, 1316, 1258440676112215),
   (214266, true, 350142, 1, 163866456),
   (214305, true, 616225, 1, 453541600),
   (214319, true, 36919631, 1, 224325533880),
   (214341, true, 800482721809, 1918, 123449254117536815),
   (214346, true, 375976709317, 1231, 116107686294502749),
   (214377, false, 178752, 1, 50034600),
   (214385, true, 5164169895361, 3245, 10554796630481342484)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1077

#print axioms CongruentPoints1077.on_curve
#print axioms CongruentPoints1077.indep
#print axioms CongruentPoints1077.count
