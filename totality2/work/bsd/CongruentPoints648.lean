/-
  bsd/CongruentPoints648.lean — T39 goal G835: points for congruent curves in 128401–128600 with Tunnell A = 2B
  (n = 128405, 128441, 128451, 128469, 128479, 128481, 128494, 128506, 128535, 128557, 128590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints648
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (128405, false, 14400, 1, 15311400),
   (128441, true, 4456192, 3, 9084868624),
   (128451, false, 191368725, 43, 1945925241840),
   (128469, true, 1654525, 1, 2121762860),
   (128479, true, 10019096508220969, 21942, 1002846730329333790206605),
   (128481, true, 32297918652791089, 93815, 5800901127263888659465312),
   (128494, true, 561044442841, 1660, 325977893879975139),
   (128506, false, 4802, 1, 8898792),
   (128535, true, 86949225, 26, 30005570925),
   (128557, true, 59525931243025, 20276, 211294744851998018055),
   (128590, true, 150321710, 17, 1785821914800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints648

#print axioms CongruentPoints648.on_curve
#print axioms CongruentPoints648.indep
#print axioms CongruentPoints648.count
