/-
  bsd/CongruentPoints66.lean — T39 goal G120: points for congruent curves in 12401–12600 with Tunnell A = 2B
  (n = 12414, 12415, 12423, 12426, 12430, 12435, 12445, 12461, 12469, 12505, 12513, 12534, 12543, 12545, 12551, 12558, 12565, 12570, 12590, 12595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints66
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (12414, false, 331350, 29, 6006650760),
   (12415, true, 526473025, 196, 5115613104225),
   (12423, true, 10173277190902225, 276149, 1021645120722227565405560),
   (12426, true, 16758, 1, 1455552),
   (12430, false, 3971, 5, 19580583),
   (12435, true, 687241, 6, 432274589),
   (12445, true, 93025, 2, 23968425),
   (12461, true, 40208281, 52, 139124425155),
   (12469, false, 3047653, 23, 10212334776),
   (12505, false, 4900, 1, 805350),
   (12513, true, 235225, 4, 59888285),
   (12534, true, 478242, 1, 330614856),
   (12543, true, 647498636929, 2945, 513618524252488592),
   (12545, true, 5154502145, 448, 322912632353025),
   (12551, false, 17276287, 116, 698289056577),
   (12558, true, 15600, 1, 1155960),
   (12565, true, 4510835, 17, 5683652100),
   (12570, true, 5266830, 13, 11060343000),
   (12590, false, 1030410, 11, 1138972200),
   (12595, true, 1311025, 8, 1183855575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints66

#print axioms CongruentPoints66.on_curve
#print axioms CongruentPoints66.indep
#print axioms CongruentPoints66.count
