/-
  bsd/CongruentPoints65.lean — T39 goal G119: points for congruent curves in 12201–12400 with Tunnell A = 2B
  (n = 12205, 12209, 12215, 12241, 12245, 12246, 12257, 12259, 12261, 12269, 12270, 12271, 12306, 12309, 12319, 12331, 12349, 12361, 12369, 12374, 12378, 12382, 12383, 12389, 12390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints65
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (12205, true, 30085225, 22, 161805223725),
   (12209, true, 177241, 1, 74441220),
   (12215, true, 550115681157025, 136197, 11757422453064847663600),
   (12241, true, 10522660138225, 28992, 7153303448677871305),
   (12245, true, 303676, 3, 155937626),
   (12246, false, 11163, 1, 531981),
   (12257, false, 9707647, 52, 98734833345),
   (12259, true, 284089, 2, 149146725),
   (12261, true, 13467, 1, 646416),
   (12269, true, 1087567408225, 2522, 1131262501625970345),
   (12270, true, 167281, 2, 65406871),
   (12271, true, 8392609, 23, 15410881200),
   (12306, true, 2999094, 5, 5166399672),
   (12309, false, 1829883, 19, 5477587236),
   (12319, true, 12769, 1, 379680),
   (12331, true, 344619, 1, 202176480),
   (12349, false, 298116, 5, 43809402),
   (12361, false, 158604743, 119, 932707784184),
   (12369, true, 13552, 1, 644644),
   (12374, false, 892607, 12, 1457001953),
   (12378, true, 95922, 1, 29459880),
   (12382, true, 1726082, 7, 2123025120),
   (12383, true, 2463176828, 103, 122074463699790),
   (12389, true, 3227070924025, 4318, 5782255822409930565),
   (12390, true, 13125, 1, 496125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 25 := rfl

end CongruentPoints65

#print axioms CongruentPoints65.on_curve
#print axioms CongruentPoints65.indep
#print axioms CongruentPoints65.count
