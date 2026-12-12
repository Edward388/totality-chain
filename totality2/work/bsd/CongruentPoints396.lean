/-
  bsd/CongruentPoints396.lean — T39 goal G604: points for congruent curves in 78001–78200 with Tunnell A = 2B
  (n = 78062, 78082, 78085, 78090, 78119, 78135, 78145, 78151, 78181, 78189, 78190, 78195, 78199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints396
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (78062, true, 132471214, 15, 1511231609312),
   (78082, false, 19600, 1, 10581480),
   (78085, true, 19443243085, 177, 2689602129223100),
   (78090, true, 86640, 1, 11046600),
   (78119, true, 232992182951, 1711, 21499871067455880),
   (78135, false, 21997815, 17, 23914585800),
   (78145, false, 2500, 1, 3905250),
   (78151, true, 43309561, 17, 243195063720),
   (78181, true, 1766445671929, 4290, 1361923482451691717),
   (78189, true, 10138507, 7, 29888318636),
   (78190, true, 38690890, 9, 237418867000),
   (78195, true, 28844400, 19, 31844720700),
   (78199, true, 1296510170197225, 56434, 45814169939065969194195)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints396

#print axioms CongruentPoints396.on_curve
#print axioms CongruentPoints396.indep
#print axioms CongruentPoints396.count
