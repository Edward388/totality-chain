/-
  bsd/CongruentPoints956.lean — T39 goal G881: points for congruent curves in 190001–190200 with Tunnell A = 2B
  (n = 190001, 190003, 190009, 190038, 190057, 190117, 190145, 190146, 190190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints956
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (190001, true, 368371249, 1, 7070148441600),
   (190003, false, 275, 1, 3150840),
   (190009, true, 10433888403409, 4949, 30164862380768520600),
   (190038, false, 665858, 3, 1285532920),
   (190057, true, 68648778457, 349, 16933113297866220),
   (190117, false, 1136356, 5, 4919678478),
   (190145, false, 620944, 89, 1186837072596),
   (190146, false, 2370192, 127, 4721568230808),
   (190190, true, 3285100, 3, 5082049700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints956

#print axioms CongruentPoints956.on_curve
#print axioms CongruentPoints956.indep
#print axioms CongruentPoints956.count
