/-
  bsd/CongruentPoints582.lean — T39 goal G786: points for congruent curves in 115201–115400 with Tunnell A = 2B
  (n = 115210, 115221, 115255, 115267, 115270, 115373, 115390, 115391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints582
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (115210, false, 50410, 1, 23259600),
   (115221, true, 118803, 1, 9979452),
   (115255, false, 2414916, 221, 8747728528098),
   (115267, true, 314194903867, 1507, 97395753900137160),
   (115270, false, 100820, 1, 17742900),
   (115373, false, 813604, 5, 2496011694),
   (115390, true, 1656490, 3, 1660967000),
   (115391, true, 8955648, 7, 20783834448)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints582

#print axioms CongruentPoints582.on_curve
#print axioms CongruentPoints582.indep
#print axioms CongruentPoints582.count
