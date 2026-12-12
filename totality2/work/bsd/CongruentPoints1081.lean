/-
  bsd/CongruentPoints1081.lean — T39 goal G893: points for congruent curves in 215001–215200 with Tunnell A = 2B
  (n = 215039, 215059, 215065, 215070, 215086, 215105, 215166, 215171, 215183, 215189), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1081
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (215039, true, 30437793, 11, 87133255428),
   (215059, true, 186178192852369, 24472, 1834407460225855535175),
   (215065, true, 2259040537303225, 100596, 28782237824844327134675),
   (215070, true, 16295070, 1, 65772828000),
   (215086, false, 5417044, 11, 59246282940),
   (215105, true, 2134495, 3, 1313418700),
   (215166, true, 8516494, 3, 24202687600),
   (215171, false, 75779, 1, 55437360),
   (215183, true, 27950824225, 313, 3068329463451840),
   (215189, false, 43264, 1, 43845360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1081

#print axioms CongruentPoints1081.on_curve
#print axioms CongruentPoints1081.indep
#print axioms CongruentPoints1081.count
