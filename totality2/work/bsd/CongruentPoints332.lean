/-
  bsd/CongruentPoints332.lean — T39 goal G421: points for congruent curves in 65201–65400 with Tunnell A = 2B
  (n = 65201, 65221, 65231, 65246, 65251, 65255, 65258, 65262, 65305, 65310, 65330, 65351, 65365), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints332
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (65201, false, 3249, 1, 3711840),
   (65221, false, 659344, 5, 1210908804),
   (65231, true, 2750321, 5, 3672857244),
   (65246, true, 21074458, 9, 93654891352),
   (65251, true, 42890824201, 182, 8871447008176605),
   (65255, true, 1095664, 3, 968199812),
   (65258, true, 3241058, 7, 951847560),
   (65262, true, 6527094, 5, 16146165672),
   (65305, true, 18855958489, 303, 2454865863859288),
   (65310, true, 247254, 1, 118579608),
   (65330, true, 1228204, 3, 1195042492),
   (65351, false, 1002001, 5, 1291722432),
   (65365, false, 125066365, 73, 3635731814100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints332

#print axioms CongruentPoints332.on_curve
#print axioms CongruentPoints332.indep
#print axioms CongruentPoints332.count
