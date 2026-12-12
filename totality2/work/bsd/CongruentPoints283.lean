/-
  bsd/CongruentPoints283.lean — T39 goal G356: points for congruent curves in 55401–55600 with Tunnell A = 2B
  (n = 55414, 55426, 55433, 55434, 55453, 55455, 55461, 55465, 55471, 55477, 55510, 55514, 55522, 55549, 55555, 55590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints283
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (55414, false, 14024583, 26, 130082264109),
   (55426, false, 219303, 2, 15238461),
   (55433, false, 52983, 1, 3751440),
   (55434, true, 176418, 1, 70346232),
   (55453, true, 36863388, 11, 220078066110),
   (55455, false, 77841, 5, 386188452),
   (55461, true, 332668, 1, 189188902),
   (55465, false, 50625, 1, 5098500),
   (55471, true, 232713, 2, 33846813),
   (55477, true, 3334358564649025, 179896, 162244586719227321544095),
   (55510, true, 59150, 1, 4968600),
   (55514, true, 16901907883249, 16790, 26248527305182553943),
   (55522, false, 278528, 7, 1428261120),
   (55549, false, 6877, 1, 4571112),
   (55555, true, 75645, 1, 14120400),
   (55590, true, 69360, 1, 10924200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints283

#print axioms CongruentPoints283.on_curve
#print axioms CongruentPoints283.indep
#print axioms CongruentPoints283.count
