/-
  bsd/CongruentPoints942.lean — T39 goal G879: points for congruent curves in 187201–187400 with Tunnell A = 2B
  (n = 187233, 187241, 187259, 187302, 187310, 187358, 187374), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints942
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (187233, true, 69075633, 7, 569013496920),
   (187241, true, 1530913764601, 1319, 1850822358433568520),
   (187259, false, 3960100, 13, 62482061790),
   (187302, true, 153868593, 28, 570083137065),
   (187310, false, 86490, 1, 48862200),
   (187358, false, 1058, 1, 6094080),
   (187374, true, 1587762, 1, 1986701904)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints942

#print axioms CongruentPoints942.on_curve
#print axioms CongruentPoints942.indep
#print axioms CongruentPoints942.count
