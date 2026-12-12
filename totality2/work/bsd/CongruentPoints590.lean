/-
  bsd/CongruentPoints590.lean — T39 goal G797: points for congruent curves in 116801–117000 with Tunnell A = 2B
  (n = 116830, 116831, 116839, 116853, 116857, 116870, 116890, 116915, 116942, 116949, 116961, 116966, 116985, 116994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints590
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (116830, true, 1336593018708025, 47956, 47867613940005538226925),
   (116831, true, 18935609, 5, 81412298352),
   (116839, false, 2214144, 5, 2834888496),
   (116853, false, 61347, 1, 24633180),
   (116857, true, 7419331584025, 3009, 20002566072308781320),
   (116870, true, 6270525, 1, 15699304425),
   (116890, false, 1690, 1, 4804800),
   (116915, true, 1934960, 1, 2686666500),
   (116942, true, 236992, 1, 100348080),
   (116949, false, 7240023, 74, 1723067019891),
   (116961, true, 61818159, 5, 485498314548),
   (116966, true, 126002, 1, 16632264),
   (116985, true, 502681, 2, 130194379),
   (116994, true, 139638, 1, 28486152)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints590

#print axioms CongruentPoints590.on_curve
#print axioms CongruentPoints590.indep
#print axioms CongruentPoints590.count
