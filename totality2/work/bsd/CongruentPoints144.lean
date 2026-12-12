/-
  bsd/CongruentPoints144.lean — T39 goal G204: points for congruent curves in 27601–27800 with Tunnell A = 2B
  (n = 27606, 27613, 27629, 27645, 27646, 27651, 27671, 27674, 27699, 27727, 27742, 27761, 27787, 27789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints144
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (27606, true, 68694, 1, 16486560),
   (27613, true, 102254013, 49, 787207193760),
   (27629, true, 27387388, 3, 143320402918),
   (27645, true, 54720, 1, 11046600),
   (27646, false, 685584, 5, 72481464),
   (27651, false, 576, 1, 663480),
   (27671, true, 31423, 1, 2639532),
   (27674, true, 5534937, 2, 13019135619),
   (27699, true, 28749, 1, 1305360),
   (27727, true, 34225, 1, 3711840),
   (27742, false, 60550182, 89, 1643723198040),
   (27761, true, 78961, 1, 20771520),
   (27787, true, 127351225, 66, 446807806235),
   (27789, true, 73947, 1, 18634644)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints144

#print axioms CongruentPoints144.on_curve
#print axioms CongruentPoints144.indep
#print axioms CongruentPoints144.count
