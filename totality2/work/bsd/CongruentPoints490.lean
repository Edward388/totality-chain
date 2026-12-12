/-
  bsd/CongruentPoints490.lean — T39 goal G741: points for congruent curves in 96801–97000 with Tunnell A = 2B
  (n = 96829, 96855, 96859, 96866, 96869, 96882, 96889, 96890, 96910, 96923, 96985, 96995, 96998, 96999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints490
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (96829, true, 1249098314482225, 18198, 44131813828400181791105),
   (96855, true, 101695, 1, 9885700),
   (96859, true, 11725508901103321, 51788, 1269377926511194852628835),
   (96866, true, 160333173, 23, 1923706187403),
   (96869, true, 29196413469, 235, 4904321424890328),
   (96882, true, 396707449, 30, 7708208473043),
   (96889, false, 84100, 1, 13952190),
   (96890, true, 176890, 1, 62244000),
   (96910, true, 85377710, 1, 788890040400),
   (96923, false, 191350207, 196, 51437422632735),
   (96985, true, 107100, 1, 14869050),
   (96995, false, 6283205, 9, 11823074900),
   (96998, false, 198, 1, 1364880),
   (96999, true, 155407, 1, 47865356)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints490

#print axioms CongruentPoints490.on_curve
#print axioms CongruentPoints490.indep
#print axioms CongruentPoints490.count
