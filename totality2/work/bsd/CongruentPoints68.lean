/-
  bsd/CongruentPoints68.lean — T39 goal G122: points for congruent curves in 12801–13000 with Tunnell A = 2B
  (n = 12805, 12809, 12813, 12831, 12833, 12846, 12855, 12859, 12862, 12889, 12898, 12901, 12903, 12927, 12929, 12930, 12935, 12937, 12962, 12966, 12986, 12990, 12994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints68
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (12805, false, 311364, 17, 2057637834),
   (12809, true, 470933401, 167, 6659232226920),
   (12813, true, 15987, 1, 1208880),
   (12831, true, 344604, 5, 73917558),
   (12833, true, 77383426336225, 39649, 657185380465160195040),
   (12846, false, 150, 1, 157320),
   (12855, true, 1778776258642681, 95609, 74856972061009462898096),
   (12859, true, 13552, 1, 498036),
   (12862, true, 379429, 5, 124073283),
   (12889, true, 43797571343788249, 309120, 9162273740078742581481443),
   (12898, false, 98, 1, 127680),
   (12901, true, 1715833, 6, 2163665413),
   (12903, true, 29345217, 31, 144077858100),
   (12927, true, 52712896, 55, 256642638056),
   (12929, true, 3751969, 17, 659664720),
   (12930, true, 178605, 1, 75283425),
   (12935, true, 133225, 3, 23644700),
   (12937, false, 314721, 5, 41810208),
   (12962, true, 1197969129144453121, 7297200, 1071696113513494975633617919),
   (12966, false, 10443, 1, 785349),
   (12986, true, 223686, 1, 105614880),
   (12990, false, 5868726, 149, 698495578632),
   (12994, false, 12544, 1, 379680)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints68

#print axioms CongruentPoints68.on_curve
#print axioms CongruentPoints68.indep
#print axioms CongruentPoints68.count
