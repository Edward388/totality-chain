/-
  bsd/CongruentPoints996.lean — T39 goal G885: points for congruent curves in 198001–198200 with Tunnell A = 2B
  (n = 198003, 198006, 198011, 198030, 198049, 198055, 198061, 198066, 198101, 198105, 198170, 198194), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints996
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (198003, true, 42770298025, 106, 8833342690967795),
   (198006, false, 654267, 13, 27061977987),
   (198011, false, 14623499, 71, 3816673882560),
   (198030, true, 22149225, 2, 104174133525),
   (198049, false, 1923769, 5, 6327782496),
   (198055, true, 1821820, 3, 508157650),
   (198061, true, 99879613, 3, 998035756172),
   (198066, true, 755634, 1, 633885120),
   (198101, true, 15634577, 8, 36174025671),
   (198105, false, 1150976, 11, 25686960832),
   (198170, true, 541205, 1, 370495125),
   (198194, false, 620658, 7, 7635263376)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints996

#print axioms CongruentPoints996.on_curve
#print axioms CongruentPoints996.indep
#print axioms CongruentPoints996.count
