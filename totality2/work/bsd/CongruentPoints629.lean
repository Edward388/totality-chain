/-
  bsd/CongruentPoints629.lean — T39 goal G821: points for congruent curves in 124601–124800 with Tunnell A = 2B
  (n = 124602, 124655, 124670, 124683, 124709, 124735, 124738, 124745), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints629
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (124602, true, 52566468750, 229, 11958638385681000),
   (124655, true, 49151184861442225, 13771, 10896849108989445210216900),
   (124670, false, 3111696, 5, 312972408),
   (124683, true, 2656887025, 138, 61444015657505),
   (124709, true, 425893, 1, 265757232),
   (124735, true, 805481161, 74, 12115867035459),
   (124738, true, 869312, 1, 802132080),
   (124745, true, 4420798424137225, 79672, 289181327940973656375525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints629

#print axioms CongruentPoints629.on_curve
#print axioms CongruentPoints629.indep
#print axioms CongruentPoints629.count
