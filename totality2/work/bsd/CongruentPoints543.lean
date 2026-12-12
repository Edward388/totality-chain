/-
  bsd/CongruentPoints543.lean — T39 goal G780: points for congruent curves in 107401–107600 with Tunnell A = 2B
  (n = 107405, 107431, 107439, 107445, 107447, 107463, 107465, 107471, 107485, 107502, 107535, 107589, 107590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints543
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (107405, true, 9355725625, 142, 880353112630875),
   (107431, true, 29535670616929, 16354, 37172270907699621225),
   (107439, true, 170097, 1, 54387144),
   (107445, true, 11400741, 7, 34144182864),
   (107447, false, 77284, 5, 746447514),
   (107463, true, 3197648510809, 3605, 5143821713547929252),
   (107465, true, 83439546975625, 7316, 760367494334874454875),
   (107471, false, 11025, 1, 11224920),
   (107485, true, 562039065, 32, 13066471529475),
   (107502, true, 7429282, 3, 20077326080),
   (107535, false, 48574041, 23, 206347021452),
   (107589, false, 3054243, 7, 7509587436),
   (107590, true, 127890, 1, 24725400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints543

#print axioms CongruentPoints543.on_curve
#print axioms CongruentPoints543.indep
#print axioms CongruentPoints543.count
