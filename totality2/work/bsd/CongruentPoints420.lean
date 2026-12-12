/-
  bsd/CongruentPoints420.lean — T39 goal G636: points for congruent curves in 82801–83000 with Tunnell A = 2B
  (n = 82815, 82821, 82823, 82830, 82831, 82838, 82894, 82895, 82902, 82915, 82942, 82945, 82965), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints420
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (82815, true, 342015, 1, 194065200),
   (82821, true, 2111209, 2, 3029584915),
   (82823, true, 2245338698850025, 12282, 106393738406764391977555),
   (82830, true, 295245, 1, 153983025),
   (82831, true, 9693765292800241, 19967, 954412745509177406171280),
   (82838, false, 1372500, 7, 4475246700),
   (82894, true, 110829278, 29, 907026811152),
   (82895, true, 67743761, 28, 157366825209),
   (82902, true, 673548, 1, 548577540),
   (82915, false, 17792915, 39, 526647325400),
   (82942, true, 7868577025, 308, 6742488427905),
   (82945, false, 576, 1, 1990632),
   (82965, true, 4439040, 1, 9350992800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints420

#print axioms CongruentPoints420.on_curve
#print axioms CongruentPoints420.indep
#print axioms CongruentPoints420.count
