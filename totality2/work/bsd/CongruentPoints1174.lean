/-
  bsd/CongruentPoints1174.lean — T39 goal G902: points for congruent curves in 233601–233800 with Tunnell A = 2B
  (n = 233602, 233610, 233611, 233682, 233691, 233695, 233714, 233761, 233781, 233786), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1174
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (233602, false, 2159688159, 100, 41377090572111),
   (233610, true, 3733210, 3, 5960427200),
   (233611, false, 1894487, 4, 4434901653),
   (233682, true, 20759244, 5, 90761301972),
   (233691, true, 102295119951025, 3302, 1034302586286121828415),
   (233695, false, 36174655, 17, 343026723600),
   (233714, true, 306866482, 17, 5243734444416),
   (233761, true, 1809025, 2, 2082911385),
   (233781, false, 10192047, 14, 142619068593),
   (233786, false, 51842, 1, 51905112)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1174

#print axioms CongruentPoints1174.on_curve
#print axioms CongruentPoints1174.indep
#print axioms CongruentPoints1174.count
