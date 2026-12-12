/-
  bsd/CongruentPoints1104.lean — T39 goal G895: points for congruent curves in 219601–219800 with Tunnell A = 2B
  (n = 219605, 219646, 219666, 219674, 219693, 219697, 219733, 219767, 219785, 219786), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1104
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (219605, false, 39605, 1, 42987000),
   (219646, false, 668367, 4, 2820662313),
   (219666, true, 282534, 1, 94447080),
   (219674, true, 37792377, 8, 215655900621),
   (219693, true, 560559177025, 182, 419658091851272455),
   (219697, false, 32062959, 20, 463303672839),
   (219733, true, 293375888255004025, 790014, 140474340264685844910755845),
   (219767, true, 108560365225, 641, 19855698850947960),
   (219785, true, 78390438291555625, 165066, 21883848470737945221077875),
   (219786, true, 445578, 1, 258729408)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1104

#print axioms CongruentPoints1104.on_curve
#print axioms CongruentPoints1104.indep
#print axioms CongruentPoints1104.count
