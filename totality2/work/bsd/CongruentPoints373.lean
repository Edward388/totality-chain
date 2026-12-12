/-
  bsd/CongruentPoints373.lean — T39 goal G548: points for congruent curves in 73401–73600 with Tunnell A = 2B
  (n = 73437, 73446, 73470, 73474, 73482, 73489, 73502, 73510, 73519, 73535, 73546, 73553, 73554, 73595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints373
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (73437, true, 2965725, 1, 5105792160),
   (73446, false, 1518054, 7, 4020338160),
   (73470, false, 8670, 1, 6793200),
   (73474, false, 51842, 1, 11854752),
   (73482, true, 4053757, 7, 3749725225),
   (73489, true, 161296523934238225, 321288, 64707804428948083991248505),
   (73502, true, 77077, 1, 6441435),
   (73510, true, 246490, 1, 116808000),
   (73519, true, 377832731761, 1338, 217699975763863775),
   (73535, true, 110016, 1, 27141864),
   (73546, true, 16968204, 7, 68301666180),
   (73553, true, 3040971025, 161, 130642518673680),
   (73554, false, 8303, 4, 107234119),
   (73595, true, 83205, 1, 11197200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints373

#print axioms CongruentPoints373.on_curve
#print axioms CongruentPoints373.indep
#print axioms CongruentPoints373.count
