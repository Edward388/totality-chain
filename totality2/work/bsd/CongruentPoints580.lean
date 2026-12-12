/-
  bsd/CongruentPoints580.lean — T39 goal G786: points for congruent curves in 114801–115000 with Tunnell A = 2B
  (n = 114806, 114810, 114835, 114862, 114869, 114870, 114915, 114929, 114931, 114945, 114951, 114982, 114985, 114987), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints580
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (114806, true, 14787508775209, 2044, 56834748058466575275),
   (114810, true, 9584410, 9, 7179594400),
   (114835, true, 116365, 1, 6415800),
   (114862, true, 73074285504, 515, 17955155635909008),
   (114869, false, 16900, 1, 14770470),
   (114870, false, 2999430, 19, 71629866000),
   (114915, false, 95039781, 29, 170927136072),
   (114929, false, 73662464, 85, 7098636854784),
   (114931, true, 23835452, 11, 94508995434),
   (114945, true, 18582775, 7, 76338039700),
   (114951, true, 15998307743829889, 206142, 1926904874571600537383065),
   (114982, true, 174150, 1, 54582480),
   (114985, true, 3129361, 4, 4478115591),
   (114987, true, 11493172105801369, 308560, 375038697667794466190653)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints580

#print axioms CongruentPoints580.on_curve
#print axioms CongruentPoints580.indep
#print axioms CongruentPoints580.count
