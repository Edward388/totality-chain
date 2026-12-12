/-
  bsd/CongruentPoints210.lean — T39 goal G276: points for congruent curves in 40801–41000 with Tunnell A = 2B
  (n = 40805, 40845, 40854, 40870, 40874, 40885, 40890, 40894, 40911, 40926, 40935, 40943, 40967, 40971), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints210
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (40805, false, 32400, 1, 4464900),
   (40845, true, 2719697001, 34, 141812764788051),
   (40854, false, 51842, 3, 82881512),
   (40870, true, 124527823225, 1292, 36762463897320525),
   (40874, false, 3575138, 27, 55933544744),
   (40885, false, 39204, 1, 2297394),
   (40890, true, 126150, 1, 42386400),
   (40894, true, 374978, 1, 228249888),
   (40911, true, 91976938729, 1194, 21569041489899475),
   (40926, true, 9794956, 9, 28846145420),
   (40935, true, 390127480206025, 38883, 7608081045187671544900),
   (40943, true, 80143, 1, 19503960),
   (40967, true, 638632731025, 2304, 479858869236340295),
   (40971, true, 6640732, 1, 17112586834)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints210

#print axioms CongruentPoints210.on_curve
#print axioms CongruentPoints210.indep
#print axioms CongruentPoints210.count
