/-
  bsd/CongruentPoints838.lean — T39 goal G869: points for congruent curves in 166401–166600 with Tunnell A = 2B
  (n = 166415, 166430, 166433, 166443, 166467, 166470, 166481, 166493, 166498, 166515, 166530, 166543, 166549, 166567, 166579, 166583, 166594, 166595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints838
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (166415, true, 6265625, 1, 15678097500),
   (166430, true, 269314, 1, 109880112),
   (166433, true, 624803298025, 1071, 470254498664829220),
   (166443, false, 56035701, 755, 710218150677468),
   (166467, false, 214221, 5, 1923636708),
   (166470, false, 356789850, 1111, 3881232757972800),
   (166481, false, 2941952, 9, 22572416672),
   (166493, false, 950971275, 103, 45901297478940),
   (166498, true, 11739291850225, 3562, 39565322916783533865),
   (166515, true, 525809244435, 961, 364607729259705000),
   (166530, false, 62846, 1, 38660608),
   (166543, true, 53353049308, 9, 12323635793919190),
   (166549, false, 101, 7, 82016040),
   (166567, true, 39199772813955625, 17671, 7761129727541262632569800),
   (166579, false, 262401251, 41, 1583543188080),
   (166583, true, 10272025, 7, 19986200520),
   (166594, false, 1689717263, 1104, 8346213401083831),
   (166595, false, 12100, 1, 18277050)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints838

#print axioms CongruentPoints838.on_curve
#print axioms CongruentPoints838.indep
#print axioms CongruentPoints838.count
