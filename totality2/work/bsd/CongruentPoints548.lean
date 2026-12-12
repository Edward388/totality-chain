/-
  bsd/CongruentPoints548.lean — T39 goal G781: points for congruent curves in 108401–108600 with Tunnell A = 2B
  (n = 108438, 108454, 108471, 108485, 108511, 108515, 108521, 108542, 108562, 108570, 108583, 108589, 108597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints548
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (108438, true, 261237, 1, 121475205),
   (108454, true, 1004491953, 68, 27584656342377),
   (108471, false, 419648801, 63, 1969529988140),
   (108485, true, 93222211177225, 8954, 896149686029892759075),
   (108511, true, 3276257, 4, 5029039569),
   (108515, false, 17424, 1, 14138124),
   (108521, true, 55093996136089, 15246, 363557459725995516085),
   (108542, false, 2547216, 5, 1492959048),
   (108562, true, 421888, 1, 264800640),
   (108570, true, 889350, 1, 832431600),
   (108583, true, 33235225, 17, 63111668760),
   (108589, true, 43876435397041, 20010, 39027311737689867839),
   (108597, true, 25440000, 13, 88857658800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints548

#print axioms CongruentPoints548.on_curve
#print axioms CongruentPoints548.indep
#print axioms CongruentPoints548.count
