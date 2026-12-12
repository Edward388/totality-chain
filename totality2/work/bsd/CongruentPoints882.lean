/-
  bsd/CongruentPoints882.lean — T39 goal G873: points for congruent curves in 175201–175400 with Tunnell A = 2B
  (n = 175234, 175310, 175335, 175357, 175362, 175370, 175398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints882
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (175234, false, 73984, 1, 43207200),
   (175310, true, 90124942590, 341, 26355042130825200),
   (175335, true, 239875820805625, 2709, 3715125271281741648500),
   (175357, false, 1446767, 12, 30322911815),
   (175362, false, 2938386, 5, 5577195888),
   (175370, true, 655330, 1, 511157400),
   (175398, false, 5958863, 12, 59914611415)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints882

#print axioms CongruentPoints882.on_curve
#print axioms CongruentPoints882.indep
#print axioms CongruentPoints882.count
