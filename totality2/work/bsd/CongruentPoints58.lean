/-
  bsd/CongruentPoints58.lean — T39 goal G112: points for congruent curves in 10801–11000 with Tunnell A = 2B
  (n = 10805, 10810, 10815, 10839, 10846, 10855, 10879, 10887, 10894, 10934, 10941, 10945, 10959, 10961, 10965, 10974, 10990, 10991, 10999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints58
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (10805, true, 39605, 1, 7582800),
   (10810, false, 68890, 7, 137846400),
   (10815, true, 2890815, 1, 4915044000),
   (10839, false, 1258884, 13, 1493006130),
   (10846, true, 24738706, 45, 56627913104),
   (10855, true, 83741258550625, 65667, 635424416952790816000),
   (10879, true, 1281008, 1, 1449813372),
   (10887, false, 640452, 11, 921253950),
   (10894, false, 90506, 51, 8524407320),
   (10934, false, 260743, 74, 30573469101),
   (10941, true, 11109, 1, 202860),
   (10945, false, 14137695, 43, 54445462500),
   (10959, true, 8105276400, 223, 728061080177340),
   (10961, false, 150544, 73, 22663458300),
   (10965, false, 1295011091, 423, 53038178462852),
   (10974, true, 11532, 1, 380556),
   (10990, true, 616225, 2, 482504175),
   (10991, true, 34846808929, 1491, 4637933571255020),
   (10999, true, 80937, 1, 22812504)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints58

#print axioms CongruentPoints58.on_curve
#print axioms CongruentPoints58.indep
#print axioms CongruentPoints58.count
