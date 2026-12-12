/-
  bsd/CongruentPoints100.lean — T39 goal G158: points for congruent curves in 18801–19000 with Tunnell A = 2B
  (n = 18805, 18814, 18830, 18833, 18845, 18849, 18870, 18886, 18894, 18895, 18901, 18907, 18921, 18935, 18938, 18941, 18942, 18966, 18970, 18991, 18995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints100
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (18805, true, 57245, 1, 12936300),
   (18814, false, 14271454, 31, 41935014960),
   (18830, true, 1809025, 6, 2255854175),
   (18833, false, 136900, 41, 11713451490),
   (18845, false, 3049805, 23, 16574850600),
   (18849, true, 75119548, 13, 650486994542),
   (18870, true, 41070, 1, 7392600),
   (18886, false, 64057588, 79, 791886363996),
   (18894, true, 592012, 3, 436312844),
   (18895, true, 9825765625, 418, 917355483013125),
   (18901, false, 685028021, 511, 127925358286200),
   (18907, true, 634957, 1, 505735980),
   (18921, true, 70225, 1, 17921420),
   (18935, true, 2742339312001, 11850, 1111712696997343001),
   (18938, true, 677055231481225, 32656, 17609330829351321962715),
   (18941, false, 5208957, 17, 3840046392),
   (18942, true, 11931738, 17, 36621257400),
   (18966, true, 44109, 1, 8363745),
   (18970, true, 20230, 1, 999600),
   (18991, true, 5726449, 17, 3909970560),
   (18995, true, 3065445, 11, 3551374800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints100

#print axioms CongruentPoints100.on_curve
#print axioms CongruentPoints100.indep
#print axioms CongruentPoints100.count
