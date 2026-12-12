/-
  bsd/CongruentPoints1066.lean — T39 goal G892: points for congruent curves in 212001–212200 with Tunnell A = 2B
  (n = 212019, 212030, 212041, 212065, 212101, 212134, 212177, 212186), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1066
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (212019, false, 143209743, 26, 68724938079),
   (212030, true, 614661362293225, 34188, 13945379722071335454475),
   (212041, true, 7598474180089, 4800, 16042320112071884813),
   (212065, true, 574911535, 41, 10814921231400),
   (212101, true, 1468296894794058169, 1403430, 1705651187662471880983841947),
   (212134, false, 3932802, 7, 19081380648),
   (212177, true, 240975, 1, 56077560),
   (212186, true, 26588742025, 186, 4167063409659515)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1066

#print axioms CongruentPoints1066.on_curve
#print axioms CongruentPoints1066.indep
#print axioms CongruentPoints1066.count
