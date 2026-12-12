/-
  bsd/CongruentPoints694.lean — T39 goal G840: points for congruent curves in 137601–137800 with Tunnell A = 2B
  (n = 137609, 137613, 137643, 137671, 137678, 137694, 137706, 137715, 137741, 137753), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints694
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (137609, true, 139159, 1, 7726440),
   (137613, true, 151725, 1, 24890040),
   (137643, true, 879307, 1, 814373560),
   (137671, true, 22555879, 1, 107122708440),
   (137678, true, 1933150, 3, 2063057680),
   (137694, false, 54150, 1, 29459880),
   (137706, true, 221250, 1, 81455400),
   (137715, false, 547215, 2, 46799775),
   (137741, true, 15401961917738881, 144250, 1878067654973254967621721),
   (137753, false, 1713481, 5, 3910365228)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints694

#print axioms CongruentPoints694.on_curve
#print axioms CongruentPoints694.indep
#print axioms CongruentPoints694.count
