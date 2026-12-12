/-
  bsd/CongruentPoints1116.lean — T39 goal G897: points for congruent curves in 222001–222200 with Tunnell A = 2B
  (n = 222006, 222033, 222054, 222085, 222094, 222110, 222118, 222171, 222185, 222198), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1116
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (222006, false, 806129664, 115, 80157311980416),
   (222033, true, 292108613097, 953, 114222021288027660),
   (222054, false, 128462999, 30, 1735151705749),
   (222085, true, 23414069164399225, 126318, 3541469950779276909889925),
   (222094, false, 11027348, 9, 47199436804),
   (222110, true, 21399819210, 109, 3106617606846600),
   (222118, false, 146068, 1, 63952980),
   (222171, false, 43865471, 560, 461450091243583),
   (222185, true, 26061025, 9, 96224247100),
   (222198, false, 553536, 5, 4112312688)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1116

#print axioms CongruentPoints1116.on_curve
#print axioms CongruentPoints1116.indep
#print axioms CongruentPoints1116.count
