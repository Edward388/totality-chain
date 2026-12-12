/-
  bsd/CongruentPoints294.lean — T39 goal G367: points for congruent curves in 57601–57800 with Tunnell A = 2B
  (n = 57605, 57606, 57630, 57634, 57646, 57687, 57694, 57715, 57739, 57757, 57766, 57783, 57799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints294
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (57605, true, 23779182025, 58, 3666747002355075),
   (57606, false, 6, 7, 6914160),
   (57630, true, 19536570, 1, 86351639400),
   (57634, false, 10816, 1, 5887440),
   (57646, false, 877492, 19, 19476527532),
   (57687, true, 246225, 1, 118778940),
   (57694, true, 40820234, 19, 224301484680),
   (57715, true, 235225, 2, 21875925),
   (57739, false, 154973071, 230, 37974609989217),
   (57757, true, 613312, 3, 254907800),
   (57766, true, 1272693090769, 1046, 1434000639463436025),
   (57783, true, 813417, 1, 731764440),
   (57799, true, 3301766521, 239, 2238558742680)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints294

#print axioms CongruentPoints294.on_curve
#print axioms CongruentPoints294.indep
#print axioms CongruentPoints294.count
