/-
  bsd/CongruentPoints162.lean — T39 goal G224: points for congruent curves in 31201–31400 with Tunnell A = 2B
  (n = 31201, 31234, 31246, 31249, 31270, 31290, 31297, 31326, 31335, 31346, 31369, 31390, 31398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints162
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (31201, true, 725249, 1, 617061480),
   (31234, true, 33282, 1, 2097024),
   (31246, true, 14108657, 4, 52960940361),
   (31249, true, 5203768505329, 8911, 10434254441285360400),
   (31270, true, 16573100, 1, 67469090100),
   (31290, true, 183750, 1, 77616000),
   (31297, true, 8231111, 5, 23508053016),
   (31326, true, 4209621, 11, 3757214565),
   (31335, true, 31740, 1, 900450),
   (31346, true, 2522258, 1, 4005444528),
   (31369, true, 5547487, 1, 13065844836),
   (31390, true, 52706, 1, 9720096),
   (31398, true, 44652, 1, 6708780)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints162

#print axioms CongruentPoints162.on_curve
#print axioms CongruentPoints162.indep
#print axioms CongruentPoints162.count
