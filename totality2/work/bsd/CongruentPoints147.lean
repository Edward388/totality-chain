/-
  bsd/CongruentPoints147.lean — T39 goal G207: points for congruent curves in 28201–28400 with Tunnell A = 2B
  (n = 28213, 28217, 28221, 28230, 28231, 28234, 28237, 28241, 28246, 28254, 28281, 28282, 28294, 28329, 28343, 28345, 28354, 28374, 28378, 28381), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints147
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (28213, true, 2512225, 2, 3977857065),
   (28217, true, 3129361, 10, 2393653359),
   (28221, true, 28227, 1, 97776),
   (28230, false, 28224, 1, 97776),
   (28231, false, 7056, 1, 2296140),
   (28234, true, 21601395773, 811, 1621863930682647),
   (28237, false, 6850719, 40, 116884105071),
   (28241, true, 524164864, 15, 11999687748112),
   (28246, true, 79402, 1, 20910624),
   (28254, true, 5855650, 1, 14169600640),
   (28281, true, 734449, 5, 170392168),
   (28282, true, 1251518, 1, 1399731480),
   (28294, true, 28350, 1, 299880),
   (28329, true, 35287, 1, 3952144),
   (28343, true, 1123441005625, 5257, 853604109490618200),
   (28345, true, 179158225, 62, 1903579698225),
   (28354, true, 399886683617, 3472, 131253945326768559),
   (28374, true, 35574, 1, 4047120),
   (28378, false, 28322, 1, 299880),
   (28381, true, 214999961917129, 42550, 3061160700884220938883)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints147

#print axioms CongruentPoints147.on_curve
#print axioms CongruentPoints147.indep
#print axioms CongruentPoints147.count
