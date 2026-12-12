/-
  bsd/CongruentPoints686.lean — T39 goal G840: points for congruent curves in 136001–136200 with Tunnell A = 2B
  (n = 136030, 136034, 136038, 136115, 136145, 136149, 136183), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints686
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (136030, true, 23881562830, 27, 3690543866539600),
   (136034, false, 99458, 17, 12398346864),
   (136038, true, 882525, 1, 819159705),
   (136115, true, 2730969218437126969, 1701012, 4465925758229404304173398803),
   (136145, true, 61060881025, 189, 15040516574851300),
   (136149, true, 59602220028, 659, 1833969203786538),
   (136183, true, 11665080025, 263, 743153185759320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints686

#print axioms CongruentPoints686.on_curve
#print axioms CongruentPoints686.indep
#print axioms CongruentPoints686.count
