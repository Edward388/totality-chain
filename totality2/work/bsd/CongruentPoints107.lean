/-
  bsd/CongruentPoints107.lean — T39 goal G166: points for congruent curves in 20201–20400 with Tunnell A = 2B
  (n = 20209, 20210, 20213, 20215, 20235, 20247, 20254, 20262, 20267, 20301, 20306, 20314, 20315, 20319, 20351, 20355, 20366, 20378, 20386, 20389, 20391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints107
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (20209, true, 348686707009, 1207, 205163183880316080),
   (20210, true, 22090, 1, 1325400),
   (20213, true, 73797119775625, 58426, 224859608121459066525),
   (20215, true, 628849, 1, 498419532),
   (20235, true, 21660, 1, 1137150),
   (20247, true, 1295811125569, 7925, 283660899262073128),
   (20254, true, 511762, 3, 342090224),
   (20262, true, 2073478, 9, 1824660640),
   (20267, true, 3279280225, 366, 105328245258665),
   (20301, true, 4080501, 1, 8242612020),
   (20306, true, 2903758, 1, 4948003632),
   (20314, true, 4210802, 1, 8640565704),
   (20315, true, 1085365, 7, 450666600),
   (20319, true, 22188855975, 1039, 498745264523220),
   (20351, true, 2745649, 7, 4238871120),
   (20355, true, 23805, 1, 1904400),
   (20366, true, 169362, 1, 69192816),
   (20378, false, 559682, 9, 1161705160),
   (20386, false, 18818, 1, 1075536),
   (20389, true, 5308217857849, 3810, 12210880662510643493),
   (20391, true, 11397232, 19, 29374963156)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints107

#print axioms CongruentPoints107.on_curve
#print axioms CongruentPoints107.indep
#print axioms CongruentPoints107.count
