/-
  bsd/CongruentPoints157.lean — T39 goal G219: points for congruent curves in 30201–30400 with Tunnell A = 2B
  (n = 30205, 30206, 30230, 30234, 30247, 30270, 30277, 30279, 30295, 30301, 30305, 30381, 30387, 30394, 30399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints157
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (30205, false, 17405, 1, 3256800),
   (30206, false, 13475, 1, 3138135),
   (30230, false, 1048820, 7, 1071239100),
   (30234, true, 30258, 1, 209592),
   (30247, true, 621628, 1, 489532050),
   (30270, false, 32400, 17, 1574634600),
   (30277, true, 3171961, 10, 1684311291),
   (30279, true, 23568432501289, 22046, 89371801552531641715),
   (30295, true, 39223406401, 869, 6309938466031776),
   (30301, true, 5848093, 11, 11017807212),
   (30305, true, 235225, 2, 97768725),
   (30381, true, 1048944, 1, 1073856420),
   (30387, false, 1587, 1, 1208880),
   (30394, true, 10151596, 3, 32332833260),
   (30399, false, 27225, 1, 2231460)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints157

#print axioms CongruentPoints157.on_curve
#print axioms CongruentPoints157.indep
#print axioms CongruentPoints157.count
