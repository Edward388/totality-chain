/-
  bsd/CongruentPoints116.lean — T39 goal G175: points for congruent curves in 22001–22200 with Tunnell A = 2B
  (n = 22009, 22010, 22015, 22034, 22042, 22055, 22070, 22071, 22106, 22110, 22114, 22126, 22127, 22134, 22161, 22179, 22191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints116
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (22009, false, 467856, 5, 198074772),
   (22010, true, 28400, 1, 3024600),
   (22015, true, 34233523135, 211, 6331393744823700),
   (22034, true, 29808, 1, 3466008),
   (22042, true, 14333292, 1, 54264825300),
   (22055, false, 2371600, 13, 4428200700),
   (22070, false, 20, 1, 98700),
   (22071, false, 52983, 2, 16254819),
   (22106, false, 185585407, 116, 3166851118977),
   (22110, true, 33745690, 39, 16266635000),
   (22114, true, 378268826657, 2212, 222927731033411151),
   (22126, true, 186374106, 91, 465719179080),
   (22127, true, 23548, 1, 1236270),
   (22134, true, 46818, 1, 8926632),
   (22161, true, 49662801, 47, 58933190520),
   (22179, true, 149187, 1, 56982744),
   (22191, true, 657871201, 158, 9101057882345)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints116

#print axioms CongruentPoints116.on_curve
#print axioms CongruentPoints116.indep
#print axioms CongruentPoints116.count
