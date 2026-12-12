/-
  bsd/CongruentPoints596.lean — T39 goal G806: points for congruent curves in 118001–118200 with Tunnell A = 2B
  (n = 118001, 118034, 118038, 118054, 118063, 118066, 118079, 118105, 118110, 118118, 118123, 118174), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints596
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (118001, true, 44486377, 8, 292408956021),
   (118034, false, 637594375, 2774, 22934652802687725),
   (118038, false, 47178719, 20, 12746133071),
   (118054, false, 9841094, 17, 102479560560),
   (118063, true, 99419983495849, 21255, 836574580298016231868),
   (118066, true, 37128650, 17, 89197868760),
   (118079, true, 2146225, 3, 2731715180),
   (118105, false, 7252911, 8, 5731690713),
   (118110, true, 230640, 1, 95139000),
   (118118, false, 1058750, 3, 98421400),
   (118123, true, 6008723853006324025, 5906928, 10717910211503162656021320595),
   (118174, false, 31768547600, 1329, 36768927570838840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints596

#print axioms CongruentPoints596.on_curve
#print axioms CongruentPoints596.indep
#print axioms CongruentPoints596.count
