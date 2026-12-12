/-
  bsd/CongruentPoints87.lean — T39 goal G141: points for congruent curves in 16201–16400 with Tunnell A = 2B
  (n = 16205, 16206, 16215, 16226, 16230, 16239, 16241, 16269, 16271, 16287, 16302, 16303, 16310, 16346, 16347, 16359, 16378, 16385, 16391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints87
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (16205, false, 13927805, 41, 87369145800),
   (16206, true, 900601, 2, 852453485),
   (16215, false, 1201335, 17, 4964612400),
   (16226, false, 42350, 3, 28761040),
   (16230, true, 748845, 1, 647867025),
   (16239, true, 1366439096752129, 213094, 42524654982511957772455),
   (16241, true, 2007889, 11, 583832340),
   (16269, true, 243049, 2, 115448275),
   (16271, true, 2605525973188609, 270286, 118350588981088279090905),
   (16287, true, 198025, 3, 59249080),
   (16302, true, 2832102, 1, 4766023080),
   (16303, true, 469225, 4, 267176715),
   (16310, true, 5788286, 11, 13091536584),
   (16346, true, 18502, 1, 1179024),
   (16347, true, 18871636129, 440, 2555758980779633),
   (16359, true, 919353, 1, 881362728),
   (16378, true, 4737042, 17, 412882920),
   (16385, false, 256, 1, 262128),
   (16391, true, 15440475136969, 5778, 60634259192261573315)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints87

#print axioms CongruentPoints87.on_curve
#print axioms CongruentPoints87.indep
#print axioms CongruentPoints87.count
