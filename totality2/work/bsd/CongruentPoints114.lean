/-
  bsd/CongruentPoints114.lean — T39 goal G173: points for congruent curves in 21601–21800 with Tunnell A = 2B
  (n = 21601, 21605, 21619, 21630, 21641, 21669, 21670, 21710, 21714, 21715, 21738, 21749, 21754, 21755, 21765, 21777, 21783, 21799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints114
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (21601, false, 20449, 1, 995280),
   (21605, true, 52819530625, 432, 12103828481821375),
   (21619, true, 888576481, 174, 17913936304745),
   (21630, true, 28830, 1, 3236400),
   (21641, true, 347633, 4, 18225207),
   (21669, false, 62491299, 1673, 479446659612180),
   (21670, true, 96413680, 39, 889652863000),
   (21710, true, 1648514763025, 7946, 1175813735583512025),
   (21714, true, 99372, 1, 30568356),
   (21715, true, 123725, 1, 42844200),
   (21738, true, 144150, 1, 54103680),
   (21749, true, 36386077, 3, 219480816464),
   (21754, true, 2035897, 6, 2681398259),
   (21755, true, 1050625, 2, 1073190375),
   (21765, true, 61440, 1, 14241600),
   (21777, true, 26775, 1, 2548980),
   (21783, true, 81740422363681, 26075, 726786627767522066296),
   (21799, true, 250304041, 71, 3558022027560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints114

#print axioms CongruentPoints114.on_curve
#print axioms CongruentPoints114.indep
#print axioms CongruentPoints114.count
