/-
  bsd/CongruentPoints207.lean — T39 goal G273: points for congruent curves in 40201–40400 with Tunnell A = 2B
  (n = 40215, 40245, 40299, 40326, 40330, 40334, 40337, 40341, 40345, 40370, 40386, 40397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints207
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (40215, true, 2200335, 7, 1452221100),
   (40245, false, 1805, 1, 1708100),
   (40299, false, 106875, 7, 644601600),
   (40326, true, 82368, 1, 20612592),
   (40330, false, 3701776, 29, 64867502232),
   (40334, false, 537103, 4, 262189641),
   (40337, true, 8430433, 4, 24406103535),
   (40341, true, 42891, 1, 3017160),
   (40345, true, 6609758193025, 12122, 7514397908463660825),
   (40370, false, 3148475, 9, 1566910675),
   (40386, false, 2481354, 31, 61011142920),
   (40397, true, 1507072, 1, 1849459920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints207

#print axioms CongruentPoints207.on_curve
#print axioms CongruentPoints207.indep
#print axioms CongruentPoints207.count
