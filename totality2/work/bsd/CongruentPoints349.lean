/-
  bsd/CongruentPoints349.lean — T39 goal G474: points for congruent curves in 68601–68800 with Tunnell A = 2B
  (n = 68605, 68615, 68645, 68671, 68685, 68730, 68735, 68746, 68754, 68789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints349
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (68605, true, 432076155625, 1082, 279064385238790125),
   (68615, true, 3734625821212225, 88881, 225812186285624199966700),
   (68645, true, 4322823304808761, 250068, 33524173309147923958291),
   (68671, true, 1239011645881, 4242, 100696334089400155),
   (68685, false, 241935, 2, 64036575),
   (68730, false, 54150, 1, 9849600),
   (68735, true, 8172034190329, 603, 23361096930689817208),
   (68746, true, 112554, 1, 29898960),
   (68754, false, 4469150, 13, 22674236480),
   (68789, true, 11254768, 1, 37756932948)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints349

#print axioms CongruentPoints349.on_curve
#print axioms CongruentPoints349.indep
#print axioms CongruentPoints349.count
