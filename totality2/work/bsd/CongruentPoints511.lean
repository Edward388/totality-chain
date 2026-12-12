/-
  bsd/CongruentPoints511.lean — T39 goal G767: points for congruent curves in 101001–101200 with Tunnell A = 2B
  (n = 101001, 101003, 101010, 101031, 101041, 101085, 101090, 101094, 101099, 101101, 101122, 101145, 101146, 101158, 101166, 101194, 101199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints511
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (101001, true, 798800617089721, 7895, 22575849407152142112856),
   (101003, true, 775150747, 43, 20945665907460),
   (101010, false, 86490, 1, 15345000),
   (101031, false, 27991775, 32, 526940085455),
   (101041, true, 5770073521, 191, 337206842963760),
   (101085, true, 972321551433232225, 552344, 958288575881645182388423825),
   (101090, true, 286110, 1, 143167200),
   (101094, true, 289338, 1, 145826352),
   (101099, true, 112651, 1, 16678200),
   (101101, false, 94864, 17, 8999154780),
   (101122, true, 108578, 1, 13029360),
   (101145, false, 131769, 17, 10610710704),
   (101146, true, 12365150, 1, 43479501240),
   (101158, false, 23326132, 23, 232604134140),
   (101166, true, 69503850, 1, 579445818120),
   (101194, true, 314678, 1, 167145888),
   (101199, true, 98323887, 31, 143553411576)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints511

#print axioms CongruentPoints511.on_curve
#print axioms CongruentPoints511.indep
#print axioms CongruentPoints511.count
