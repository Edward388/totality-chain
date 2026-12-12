/-
  bsd/CongruentPoints375.lean — T39 goal G554: points for congruent curves in 73801–74000 with Tunnell A = 2B
  (n = 73805, 73807, 73811, 73815, 73829, 73834, 73855, 73861, 73905, 73970, 73981), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints375
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (73805, true, 15971892355225, 3982, 63659853823518196725),
   (73807, false, 846400, 13, 11449062360),
   (73811, false, 465124, 5, 1217842626),
   (73815, true, 157187100, 31, 1758632390550),
   (73829, true, 1549773, 1, 1927120068),
   (73834, true, 96748, 1, 19446348),
   (73855, true, 11488624225, 302, 997549338170775),
   (73861, true, 775377272286409, 71190, 18908122240135686830077),
   (73905, true, 196599, 1, 80777268),
   (73970, true, 323761, 2, 74788791),
   (73981, true, 219323772, 43, 2538933514566)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints375

#print axioms CongruentPoints375.on_curve
#print axioms CongruentPoints375.indep
#print axioms CongruentPoints375.count
