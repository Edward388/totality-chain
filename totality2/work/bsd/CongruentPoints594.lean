/-
  bsd/CongruentPoints594.lean — T39 goal G797: points for congruent curves in 117601–117800 with Tunnell A = 2B
  (n = 117605, 117626, 117645, 117651, 117654, 117678, 117697, 117705, 117730, 117735, 117739, 117746, 117762, 117771, 117799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints594
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (117605, false, 1518005, 27, 105614082100),
   (117626, false, 23044087, 14, 3357080133),
   (117645, true, 3056476, 5, 1454152526),
   (117651, true, 259917452041, 928, 122028944463481445),
   (117654, true, 3200387223961225, 158032, 71756052136929162452645),
   (117678, true, 5664978, 1, 13480426080),
   (117697, true, 4807172527748151289, 4925070, 8479858054650041089293345413),
   (117705, true, 123120, 1, 12671100),
   (117730, false, 126494480, 33, 234959568200),
   (117735, false, 88935, 1, 23007600),
   (117739, false, 2808976, 25, 123241715268),
   (117746, false, 817216, 5, 2556455952),
   (117762, true, 1839418199064825625, 3701922, 1197032436327012196810701475),
   (117771, true, 216230500275, 767, 95247289765528740),
   (117799, true, 194815515004, 395, 85603967706713742)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints594

#print axioms CongruentPoints594.on_curve
#print axioms CongruentPoints594.indep
#print axioms CongruentPoints594.count
