/-
  bsd/CongruentPoints1100.lean — T39 goal G895: points for congruent curves in 218801–219000 with Tunnell A = 2B
  (n = 218823, 218829, 218870, 218909, 218922, 218926, 218945, 218946, 218966, 218983), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1100
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (218823, false, 191748, 1, 46168290),
   (218829, true, 5161154908, 151, 94825181219678),
   (218870, true, 453005, 1, 266949375),
   (218909, false, 1276292, 3, 1695609818),
   (218922, true, 5678704, 5, 3608816392),
   (218926, true, 219122, 1, 4337424),
   (218945, true, 4251277461716041, 101394, 235149363959779165198211),
   (218946, false, 2698094, 5, 7822776304),
   (218966, false, 74071042146, 1387, 112858345285686600),
   (218983, true, 57569928625225, 1687, 436785374253634760040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1100

#print axioms CongruentPoints1100.on_curve
#print axioms CongruentPoints1100.indep
#print axioms CongruentPoints1100.count
