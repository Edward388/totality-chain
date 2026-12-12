/-
  bsd/CongruentPoints230.lean — T39 goal G299: points for congruent curves in 44801–45000 with Tunnell A = 2B
  (n = 44801, 44814, 44870, 44871, 44902, 44943, 44945, 44947, 44970, 44986), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints230
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (44801, true, 201601, 1, 88255440),
   (44814, false, 2500707, 37, 96936532407),
   (44870, true, 28761670, 9, 153012084400),
   (44871, true, 4703541625225, 8909, 6663286062055908980),
   (44902, false, 1306389150, 763, 943643662622760),
   (44943, true, 3987999, 5, 7641409932),
   (44945, false, 43264, 1, 2532816),
   (44947, false, 29216943, 184, 8223821583705),
   (44970, true, 108045, 1, 32292225),
   (44986, true, 13673254, 17, 15658972560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints230

#print axioms CongruentPoints230.on_curve
#print axioms CongruentPoints230.indep
#print axioms CongruentPoints230.count
