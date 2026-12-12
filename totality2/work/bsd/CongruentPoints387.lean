/-
  bsd/CongruentPoints387.lean — T39 goal G593: points for congruent curves in 76201–76400 with Tunnell A = 2B
  (n = 76205, 76214, 76217, 76241, 76245, 76246, 76270, 76279, 76299, 76341, 76358, 76362, 76373, 76377, 76381, 76382, 76385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints387
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (76205, true, 34783631995225, 21362, 4566840293873306475),
   (76214, true, 27398933, 11, 135049340757),
   (76217, false, 18755551, 140, 6469021632207),
   (76241, true, 295736809, 57, 2778340097260),
   (76245, true, 1221025, 4, 57388175),
   (76246, true, 28231254, 1, 150000832800),
   (76270, true, 1141426225, 102, 27719986566025),
   (76279, true, 212521, 1, 91443960),
   (76299, true, 769129, 2, 619148845),
   (76341, false, 759027, 7, 3191190948),
   (76358, false, 6135650, 9, 1931442760),
   (76362, true, 617838, 1, 481913640),
   (76373, true, 507375625, 74, 6470726093475),
   (76377, false, 139167, 2, 101458665),
   (76381, true, 7809754784515489, 312330, 206787375813072994566263),
   (76382, false, 27530100, 19, 8151592020),
   (76385, true, 4527213675625, 3471, 9431549692894785500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints387

#print axioms CongruentPoints387.on_curve
#print axioms CongruentPoints387.indep
#print axioms CongruentPoints387.count
