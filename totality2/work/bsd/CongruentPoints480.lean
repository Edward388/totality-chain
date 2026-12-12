/-
  bsd/CongruentPoints480.lean — T39 goal G725: points for congruent curves in 94801–95000 with Tunnell A = 2B
  (n = 94829, 94830, 94877, 94889, 94902, 94911, 94942, 94963, 94981, 94990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints480
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (94829, true, 223573, 1, 95732868),
   (94830, true, 27754939230, 323, 4320178905391200),
   (94877, true, 387963928784925025, 1696118, 171732769846342051259396055),
   (94889, true, 114971084116849, 34029, 362821840273978545880),
   (94902, true, 39875946332640625, 506338, 6308748700171660635700375),
   (94911, true, 160646453511, 1199, 33986652646140900),
   (94942, false, 102166250, 33, 160432836200),
   (94963, true, 8383419, 5, 23279823072),
   (94981, true, 193819, 1, 74380440),
   (94990, true, 126099225, 8, 1414370940675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints480

#print axioms CongruentPoints480.on_curve
#print axioms CongruentPoints480.indep
#print axioms CongruentPoints480.count
