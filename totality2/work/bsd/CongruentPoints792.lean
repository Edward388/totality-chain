/-
  bsd/CongruentPoints792.lean — T39 goal G855: points for congruent curves in 157201–157400 with Tunnell A = 2B
  (n = 157210, 157251, 157254, 157265, 157287, 157321, 157334, 157355, 157398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints792
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (157210, false, 4143372831, 1204, 14666900909654097),
   (157251, true, 2752387, 3, 3916396484),
   (157254, false, 30246, 1, 26838000),
   (157265, true, 39753025, 3, 250483905100),
   (157287, true, 273397655953089889, 1068630, 107773023159431118833053463),
   (157321, true, 2614207874955625, 25848, 133554601216187628937525),
   (157334, true, 302674271846, 235, 166450169028353856),
   (157355, false, 156816, 1, 5153148),
   (157398, false, 157323, 1, 1927035)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints792

#print axioms CongruentPoints792.on_curve
#print axioms CongruentPoints792.indep
#print axioms CongruentPoints792.count
