/-
  bsd/CongruentPoints274.lean — T39 goal G346: points for congruent curves in 53601–53800 with Tunnell A = 2B
  (n = 53601, 53605, 53618, 53630, 53634, 53635, 53641, 53654, 53669, 53671, 53679, 53686, 53690, 53709, 53710, 53737, 53751, 53761, 53781, 53790, 53799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints274
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (53601, false, 6346457, 11, 3367714688),
   (53605, true, 680805, 1, 559994400),
   (53618, true, 367353, 2, 180765165),
   (53630, false, 316231, 14, 5908394253),
   (53634, true, 34245309, 25, 40991634873),
   (53635, true, 155552709715, 821, 59670339138091500),
   (53641, true, 157609, 1, 58835400),
   (53654, true, 347778, 1, 202638648),
   (53669, true, 800156, 1, 714139230),
   (53671, true, 3129344, 5, 5001107328),
   (53679, true, 309043710889, 2325, 59121534052452088),
   (53686, true, 84770194, 11, 778190380920),
   (53690, false, 4747210, 11, 9662811600),
   (53709, true, 85683, 1, 19541808),
   (53710, true, 117900, 1, 36038100),
   (53737, false, 1245456, 5, 562036572),
   (53751, true, 309867015649, 949, 170371795989143800),
   (53761, true, 52039190641, 966, 3155247167601185),
   (53781, true, 96867264, 41, 342365236200),
   (53790, true, 29825290, 13, 155133301400),
   (53799, true, 790000, 3, 554824900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints274

#print axioms CongruentPoints274.on_curve
#print axioms CongruentPoints274.indep
#print axioms CongruentPoints274.count
