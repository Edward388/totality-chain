/-
  bsd/CongruentPoints306.lean — T39 goal G381: points for congruent curves in 60001–60200 with Tunnell A = 2B
  (n = 60006, 60009, 60054, 60055, 60065, 60078, 60113, 60114, 60115, 60119, 60130, 60141, 60151, 60159, 60177, 60191, 60198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints306
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (60006, true, 337842, 1, 193245624),
   (60009, true, 439873441, 80, 4497674677489),
   (60054, false, 3600, 1, 3596760),
   (60055, true, 1229554225, 142, 7471895129025),
   (60065, true, 555025, 3, 93706100),
   (60078, false, 344669747, 101, 9407944256815),
   (60113, true, 819025, 1, 739218480),
   (60114, true, 4027122, 1, 8080603344),
   (60115, true, 78477717325225, 35612, 164880180242596754325),
   (60119, true, 292681, 1, 154964040),
   (60130, true, 108045, 1, 29506575),
   (60141, false, 950907, 7, 2719945332),
   (60151, true, 2270349533794225, 153683, 84381312300699087963120),
   (60159, true, 79233, 1, 14514192),
   (60177, true, 593915665048225, 94062, 6413569065085352843465),
   (60191, false, 190969, 5, 652269696),
   (60198, false, 3750, 1, 3679200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints306

#print axioms CongruentPoints306.on_curve
#print axioms CongruentPoints306.indep
#print axioms CongruentPoints306.count
