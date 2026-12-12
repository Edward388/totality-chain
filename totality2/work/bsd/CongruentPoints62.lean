/-
  bsd/CongruentPoints62.lean — T39 goal G116: points for congruent curves in 11601–11800 with Tunnell A = 2B
  (n = 11607, 11615, 11629, 11635, 11641, 11659, 11663, 11679, 11685, 11713, 11715, 11726, 11733, 11735, 11753, 11765, 11778, 11789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints62
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (11607, true, 4410472057618225, 608817, 64493941633023277929860),
   (11615, true, 3684611401, 430, 181739619472899),
   (11629, true, 7953410341, 777, 333277898898860),
   (11635, true, 47385, 2, 1939275),
   (11641, true, 582750551161, 1039, 444757250537224680),
   (11659, true, 22161089, 20, 101988395937),
   (11663, true, 22790431225, 143, 3440369054469060),
   (11679, true, 186334672225, 2134, 77088041079564905),
   (11685, true, 163181025, 118, 159614354025),
   (11713, true, 70225, 2, 13862415),
   (11715, true, 499059, 5, 285461748),
   (11726, true, 15803122, 9, 62708803984),
   (11733, true, 53067, 1, 11922120),
   (11735, true, 54407810107225, 67587, 68665354479910357300),
   (11753, true, 15625, 1, 1287000),
   (11765, true, 2129465, 8, 2906719725),
   (11778, false, 268203, 7, 264646395),
   (11789, true, 803866807977025, 31682, 22789200365666869633785)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints62

#print axioms CongruentPoints62.on_curve
#print axioms CongruentPoints62.indep
#print axioms CongruentPoints62.count
