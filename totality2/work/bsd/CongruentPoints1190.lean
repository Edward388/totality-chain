/-
  bsd/CongruentPoints1190.lean — T39 goal G904: points for congruent curves in 236801–237000 with Tunnell A = 2B
  (n = 236809, 236810, 236821, 236857, 236910, 236951, 236958), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1190
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (236809, true, 531991, 1, 347459160),
   (236810, true, 1317260, 1, 1487213700),
   (236821, true, 298872627412489, 25530, 4424470012033204146013),
   (236857, true, 162895175874625908025, 1884528, 2079009834552619836771297425005),
   (236910, false, 11094, 1, 24925896),
   (236951, true, 14631563521, 235, 791802493231944),
   (236958, false, 98283, 1, 67595355)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1190

#print axioms CongruentPoints1190.on_curve
#print axioms CongruentPoints1190.indep
#print axioms CongruentPoints1190.count
