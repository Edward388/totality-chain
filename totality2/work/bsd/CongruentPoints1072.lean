/-
  bsd/CongruentPoints1072.lean — T39 goal G892: points for congruent curves in 213201–213400 with Tunnell A = 2B
  (n = 213213, 213231, 213233, 213241, 213265, 213285, 213315, 213317, 213353, 213366, 213378), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1072
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (213213, true, 3099525, 1, 5443932780),
   (213231, false, 1774224, 5, 6695773524),
   (213233, false, 6005783, 24, 300636627445),
   (213241, false, 1266875687, 97, 55376941621848),
   (213265, true, 931225, 2, 360384075),
   (213285, true, 2836734121, 100, 99613895387669),
   (213315, true, 2031360, 1, 2879204400),
   (213317, true, 12481643845969, 2850, 43669916290119444047),
   (213353, false, 2411983, 8, 20872877655),
   (213366, true, 66842898, 11, 504082648728),
   (213378, false, 156610058, 31, 1656508677560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1072

#print axioms CongruentPoints1072.on_curve
#print axioms CongruentPoints1072.indep
#print axioms CongruentPoints1072.count
