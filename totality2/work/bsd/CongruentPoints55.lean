/-
  bsd/CongruentPoints55.lean — T39 goal G109: points for congruent curves in 10201–10400 with Tunnell A = 2B
  (n = 10229, 10230, 10231, 10261, 10263, 10270, 10295, 10302, 10329, 10335, 10337, 10346, 10355, 10366, 10370, 10371, 10373, 10374, 10385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints55
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (10229, false, 4900, 1, 628530),
   (10230, true, 3382720, 17, 3023306000),
   (10231, true, 37167545116, 1119, 6726392869815190),
   (10261, true, 15627100, 33, 43185446830),
   (10263, true, 3191793, 17, 2106583380),
   (10270, true, 5340400, 21, 6539319800),
   (10295, true, 42025, 2, 1718925),
   (10302, true, 262701, 5, 26532801),
   (10329, false, 1115136, 29, 9097244640),
   (10335, true, 39621950940, 109, 7886815809637050),
   (10337, false, 2772225, 17, 1853531280),
   (10346, false, 1251362, 11, 39733512),
   (10355, true, 59405, 1, 14257200),
   (10366, true, 10658, 1, 255792),
   (10370, true, 93025, 2, 25395825),
   (10371, true, 1883561360041, 9048, 2307535294211648405),
   (10373, true, 15548, 1, 1444170),
   (10374, true, 28158, 1, 4392648),
   (10385, true, 139159, 1, 51767148)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints55

#print axioms CongruentPoints55.on_curve
#print axioms CongruentPoints55.indep
#print axioms CongruentPoints55.count
