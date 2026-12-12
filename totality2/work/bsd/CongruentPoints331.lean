/-
  bsd/CongruentPoints331.lean — T39 goal G418: points for congruent curves in 65001–65200 with Tunnell A = 2B
  (n = 65019, 65031, 65041, 65042, 65054, 65059, 65086, 65087, 65089, 65102, 65110, 65135, 65161, 65190, 65198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints331
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (65019, false, 7056, 1, 5429340),
   (65031, true, 106390716, 31, 888096501810),
   (65041, true, 21918817, 7, 101527960344),
   (65042, false, 28322, 3, 98398720),
   (65054, false, 18106979, 185, 9473841154569),
   (65059, true, 37085256475, 669, 4422805173766520),
   (65086, false, 25886, 1, 9607920),
   (65087, true, 11411953, 12, 21993960905),
   (65089, true, 307029754494459649, 2098529, 60962612697876346920968160),
   (65102, false, 509894, 5, 1103675496),
   (65110, false, 33309460, 31, 305699431500),
   (65135, false, 53361, 1, 8628312),
   (65161, false, 361, 1, 1238040),
   (65190, true, 2034010, 1, 2899388800),
   (65198, true, 91630317025, 1032, 18098006823502255)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints331

#print axioms CongruentPoints331.on_curve
#print axioms CongruentPoints331.indep
#print axioms CongruentPoints331.count
