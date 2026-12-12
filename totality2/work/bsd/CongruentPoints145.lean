/-
  bsd/CongruentPoints145.lean — T39 goal G205: points for congruent curves in 27801–28000 with Tunnell A = 2B
  (n = 27805, 27807, 27811, 27813, 27833, 27839, 27897, 27898, 27911, 27913, 27921, 27965, 27966, 27987, 27989, 27995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints145
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (27805, false, 111005, 3, 74723500),
   (27807, false, 1185167, 12, 4163878025),
   (27811, false, 1764, 1, 1165710),
   (27813, true, 48387, 1, 8709660),
   (27833, true, 80284915234225, 46506, 475982055400428108415),
   (27839, true, 231361, 1, 110476080),
   (27897, true, 10414535937, 64, 1062756433211265),
   (27898, false, 2650384, 25, 28056362664),
   (27911, true, 27624102025, 851, 3129418175244660),
   (27913, true, 42025, 1, 6440280),
   (27921, true, 24053737700521, 21957, 97767950707941510320),
   (27965, true, 22344035, 13, 103229441700),
   (27966, true, 62658, 1, 14035392),
   (27987, true, 13741617, 4, 50912690985),
   (27989, true, 4174653980809, 11330, 4343263165447241373),
   (27995, true, 259081, 2, 118918179)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints145

#print axioms CongruentPoints145.on_curve
#print axioms CongruentPoints145.indep
#print axioms CongruentPoints145.count
