/-
  bsd/CongruentPoints618.lean — T39 goal G820: points for congruent curves in 122401–122600 with Tunnell A = 2B
  (n = 122406, 122414, 122415, 122430, 122455, 122507, 122513, 122518, 122546, 122558, 122590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints618
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (122406, true, 108574122, 29, 359597492064),
   (122414, true, 142578, 1, 27601392),
   (122415, true, 1400305389025, 819, 1654193117371770100),
   (122430, false, 462216975, 182, 86619207641175),
   (122455, true, 15813069199225, 4182, 62302326962894006725),
   (122507, false, 218986831, 550, 548387694005697),
   (122513, true, 18326895577228225, 262364, 2202764259867827672255265),
   (122518, true, 6874582, 7, 8782247760),
   (122546, true, 7061518, 7, 9874472112),
   (122558, true, 591318677532025, 66758, 5509193014912632988845),
   (122590, false, 9601555275, 1129, 15282425518739925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints618

#print axioms CongruentPoints618.on_curve
#print axioms CongruentPoints618.indep
#print axioms CongruentPoints618.count
