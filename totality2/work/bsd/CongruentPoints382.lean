/-
  bsd/CongruentPoints382.lean — T39 goal G576: points for congruent curves in 75201–75400 with Tunnell A = 2B
  (n = 75210, 75229, 75233, 75255, 75279, 75287, 75310, 75335, 75354), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints382
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (75210, true, 1441525, 1, 1728388475),
   (75229, true, 795971, 1, 706964280),
   (75233, true, 347967, 1, 200406360),
   (75255, false, 74529, 1, 2846844),
   (75279, true, 1259388, 1, 1410789042),
   (75287, true, 17989515625, 49, 2412721969671000),
   (75310, false, 131963860, 43, 510595287300),
   (75335, true, 116396266415, 863, 34792671911669100),
   (75354, true, 78345474, 13, 684236670840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints382

#print axioms CongruentPoints382.on_curve
#print axioms CongruentPoints382.indep
#print axioms CongruentPoints382.count
