/-
  bsd/CongruentPoints496.lean — T39 goal G752: points for congruent curves in 98001–98200 with Tunnell A = 2B
  (n = 98014, 98023, 98042, 98085, 98106, 98115, 98135, 98141, 98161, 98169, 98186, 98195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints496
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (98014, false, 10642023, 226, 16331125150179),
   (98023, true, 96609995537605225, 496179, 29076527011199864390724140),
   (98042, true, 9946048, 9, 18885058640),
   (98085, true, 148010265, 8, 1799064771075),
   (98106, true, 214533, 1, 88368093),
   (98115, false, 105701001765, 1229, 33770907081250200),
   (98135, true, 103847207397025, 12566, 1046411596837700030775),
   (98141, false, 3674891, 7, 5946034380),
   (98161, true, 4021948, 3, 7868941262),
   (98169, true, 74706609, 20, 549317695977),
   (98186, true, 814419928597, 2861, 118945676849801109),
   (98195, true, 588245, 1, 444836700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints496

#print axioms CongruentPoints496.on_curve
#print axioms CongruentPoints496.indep
#print axioms CongruentPoints496.count
