/-
  bsd/CongruentPoints586.lean — T39 goal G797: points for congruent curves in 116001–116200 with Tunnell A = 2B
  (n = 116030, 116034, 116049, 116053, 116070, 116085, 116090, 116137, 116153, 116157, 116186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints586
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (116030, true, 237601708830, 1399, 34061398780687200),
   (116034, false, 8950928, 9, 8576359064),
   (116049, true, 146652, 1, 34336566),
   (116053, true, 334998705853, 1251, 162924394496615920),
   (116070, true, 421350, 1, 262922400),
   (116085, true, 171677725, 1, 2249421413300),
   (116090, false, 2840890, 7, 8306485200),
   (116137, false, 5687, 1, 8747640),
   (116153, true, 452025, 1, 293704320),
   (116157, false, 3459600, 17, 62106566220),
   (116186, true, 1184908, 1, 1283597988)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints586

#print axioms CongruentPoints586.on_curve
#print axioms CongruentPoints586.indep
#print axioms CongruentPoints586.count
