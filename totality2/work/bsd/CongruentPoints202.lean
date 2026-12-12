/-
  bsd/CongruentPoints202.lean — T39 goal G268: points for congruent curves in 39201–39400 with Tunnell A = 2B
  (n = 39202, 39205, 39209, 39214, 39219, 39221, 39237, 39243, 39246, 39263, 39265, 39270, 39271, 39278, 39295, 39311, 39319, 39331, 39333, 39338, 39346, 39353, 39358, 39395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints202
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (39202, false, 2, 1, 55440),
   (39205, false, 285605, 3, 110728700),
   (39209, true, 9938884521654126025, 15813952, 5117503457142885893207505915),
   (39214, true, 45486, 1, 4915680),
   (39219, false, 374544, 5, 554543604),
   (39221, false, 33813, 1, 3654456),
   (39237, true, 8008749337168571161, 1813550, 22661604877636247581156140341),
   (39243, false, 10443, 1, 3865680),
   (39246, true, 1181468125, 23, 40603731886025),
   (39263, false, 63, 1, 311640),
   (39265, false, 5625, 1, 2914500),
   (39270, true, 41650, 1, 2832200),
   (39271, true, 37947135319, 75, 7391985995548628),
   (39278, true, 95922, 1, 27103440),
   (39295, true, 3834705625, 302, 84475012591125),
   (39311, false, 36100, 1, 2956590),
   (39319, true, 345157425001, 911, 201872065339941240),
   (39331, true, 2183505673561, 7062, 1417467050866125035),
   (39333, true, 25346232025, 572, 3476422687963805),
   (39338, true, 180625, 2, 37692825),
   (39346, true, 291789936, 85, 1123926201816),
   (39353, false, 44246687, 36, 168723272465),
   (39358, false, 8766100, 1441, 241971485569380),
   (39395, true, 1310802025, 122, 42444700581075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints202

#print axioms CongruentPoints202.on_curve
#print axioms CongruentPoints202.indep
#print axioms CongruentPoints202.count
