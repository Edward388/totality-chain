/-
  bsd/CongruentPoints604.lean — T39 goal G806: points for congruent curves in 119601–119800 with Tunnell A = 2B
  (n = 119679, 119683, 119686, 119730, 119735, 119741, 119761, 119767, 119770, 119777, 119782, 119791, 119793, 119795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints604
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (119679, true, 162729, 1, 44479260),
   (119683, true, 122525, 1, 9183720),
   (119686, false, 2047743, 8, 10562331009),
   (119730, true, 2827470, 1, 4750149600),
   (119735, true, 1234359, 1, 1364926752),
   (119741, false, 2896804, 5, 1284664494),
   (119761, true, 152561, 1, 36914760),
   (119767, true, 591062889886225, 43297, 13292714554071136903140),
   (119770, true, 3969520, 3, 7611554600),
   (119777, true, 706762225, 23, 18713613665760),
   (119782, true, 8023473, 8, 6707775255),
   (119791, true, 26183740170025, 8022, 128043979308651857165),
   (119793, true, 49528296057, 451, 9596374644383280),
   (119795, true, 7770620, 7, 14193743850)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints604

#print axioms CongruentPoints604.on_curve
#print axioms CongruentPoints604.indep
#print axioms CongruentPoints604.count
