/-
  bsd/CongruentPoints610.lean — T39 goal G815: points for congruent curves in 120801–121000 with Tunnell A = 2B
  (n = 120805, 120830, 120855, 120885, 120905, 120911, 120918, 120930, 120938, 120946, 120962, 120963, 120967), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints610
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (120805, false, 54756, 1, 25197822),
   (120830, true, 1935809, 4, 137629023),
   (120855, true, 231945, 1, 95344200),
   (120885, false, 281535, 2, 208592775),
   (120905, true, 205570358175625, 35618, 1962340019939216755875),
   (120911, true, 268730449, 47, 485660329440),
   (120918, false, 3882900, 23, 125812299060),
   (120930, true, 247254, 1, 107237592),
   (120938, true, 45481960225, 446, 8231844903040785),
   (120946, false, 22743, 2, 72877749),
   (120962, true, 1722573342, 97, 53665607420880),
   (120963, true, 1310763, 1, 1494269820),
   (120967, false, 68709878116, 755, 1520245439169402)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints610

#print axioms CongruentPoints610.on_curve
#print axioms CongruentPoints610.indep
#print axioms CongruentPoints610.count
