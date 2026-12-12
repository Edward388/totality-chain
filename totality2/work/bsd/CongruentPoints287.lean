/-
  bsd/CongruentPoints287.lean — T39 goal G360: points for congruent curves in 56201–56400 with Tunnell A = 2B
  (n = 56206, 56231, 56233, 56238, 56255, 56289, 56310, 56327, 56334, 56342, 56343, 56377), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints287
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (56206, false, 194836372, 59, 249272674908),
   (56231, true, 2148412, 3, 3060412894),
   (56233, true, 2101764025, 154, 74473291726245),
   (56238, true, 535717, 3, 128479715),
   (56255, true, 875272225, 118, 11555243769225),
   (56289, true, 58812, 1, 4132674),
   (56310, false, 1617984, 29, 60202566864),
   (56327, true, 1651225, 1, 2120589240),
   (56334, true, 836482, 3, 608495104),
   (56342, false, 48400, 1, 6345240),
   (56343, false, 219303, 2, 24327765),
   (56377, true, 133570836571225, 7176, 1543351556708148873635)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints287

#print axioms CongruentPoints287.on_curve
#print axioms CongruentPoints287.indep
#print axioms CongruentPoints287.count
