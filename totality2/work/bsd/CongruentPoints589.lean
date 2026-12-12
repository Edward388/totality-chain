/-
  bsd/CongruentPoints589.lean — T39 goal G797: points for congruent curves in 116601–116800 with Tunnell A = 2B
  (n = 116615, 116645, 116655, 116683, 116695, 116705, 116729, 116746, 116781, 116790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints589
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (116615, true, 2957728225, 159, 12939093203300),
   (116645, false, 33124, 1, 20355426),
   (116655, true, 3651822559, 149, 155582473898852),
   (116683, true, 36744796, 15, 155838181906),
   (116695, true, 165002502025, 838, 58174301844872925),
   (116705, true, 210135144025, 1001, 80033574356735700),
   (116729, false, 1737488, 13, 25902120804),
   (116746, true, 367598, 1, 211335432),
   (116781, false, 20667, 7, 822629268),
   (116790, true, 12585840, 1, 44648267400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints589

#print axioms CongruentPoints589.on_curve
#print axioms CongruentPoints589.indep
#print axioms CongruentPoints589.count
