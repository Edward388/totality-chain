/-
  bsd/CongruentPoints497.lean — T39 goal G753: points for congruent curves in 98201–98400 with Tunnell A = 2B
  (n = 98209, 98210, 98214, 98215, 98230, 98258, 98259, 98274, 98301, 98303, 98335, 98345, 98395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints497
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (98209, true, 60827610121, 734, 7400855518823325),
   (98210, false, 3486014, 9, 13350637216),
   (98214, true, 106588997776887025, 859878, 25473311448851826053585065),
   (98215, true, 309465, 1, 163254000),
   (98230, true, 99405, 1, 4804575),
   (98258, true, 802857650, 89, 5583238489920),
   (98259, true, 489778175817, 2102, 158662290031201341),
   (98274, true, 3583074, 1, 6779852640),
   (98301, false, 51483, 1, 19000764),
   (98303, true, 606390625, 58, 12516499188375),
   (98335, true, 31681904, 7, 176252455308),
   (98345, true, 1338649, 3, 1161947332),
   (98395, true, 2213232025, 122, 78066397022325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints497

#print axioms CongruentPoints497.on_curve
#print axioms CongruentPoints497.indep
#print axioms CongruentPoints497.count
