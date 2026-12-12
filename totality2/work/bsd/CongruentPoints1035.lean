/-
  bsd/CongruentPoints1035.lean — T39 goal G888: points for congruent curves in 205801–206000 with Tunnell A = 2B
  (n = 205814, 205827, 205834, 205855, 205870, 205886, 205931, 205933, 205959, 205998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1035
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (205814, true, 173604109, 9, 2276817889535),
   (205827, false, 192027, 1, 32470020),
   (205834, true, 11413674398569, 6204, 27757812342034257355),
   (205855, true, 295280404875625, 15597, 5000515668168243769000),
   (205870, false, 36919631, 60, 4497640189847),
   (205886, false, 15738028783, 1612, 67087880441080569),
   (205931, true, 308248249, 36, 2707909776595),
   (205933, true, 193179259, 5, 2684024404152),
   (205959, false, 142884, 1, 56070630),
   (205998, true, 12056304, 5, 37850766408)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1035

#print axioms CongruentPoints1035.on_curve
#print axioms CongruentPoints1035.indep
#print axioms CongruentPoints1035.count
