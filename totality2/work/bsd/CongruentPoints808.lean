/-
  bsd/CongruentPoints808.lean — T39 goal G857: points for congruent curves in 160401–160600 with Tunnell A = 2B
  (n = 160431, 160473, 160474, 160491, 160495, 160514, 160537, 160545, 160563, 160565, 160582), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints808
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (160431, false, 3814209, 5, 2422134036),
   (160473, false, 11659817759, 740, 9404900705530961),
   (160474, true, 1213682, 1, 1325340744),
   (160491, true, 408075248194136329, 485012, 259563597038152341317892325),
   (160495, true, 2685545076840025, 10678, 139167743896735671909675),
   (160514, false, 35397698, 313, 93559523685936),
   (160537, true, 1982475625, 6, 88269352124525),
   (160545, true, 689920, 1, 557326000),
   (160563, true, 26529948, 11, 93053792610),
   (160565, true, 3568321, 4, 4678068831),
   (160582, false, 5597858, 9, 27778826600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints808

#print axioms CongruentPoints808.on_curve
#print axioms CongruentPoints808.indep
#print axioms CongruentPoints808.count
