/-
  bsd/CongruentPoints763.lean — T39 goal G847: points for congruent curves in 151401–151600 with Tunnell A = 2B
  (n = 151409, 151415, 151422, 151466, 151529, 151530, 151547, 151554, 151570, 151590, 151599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints763
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (151409, false, 76144250983, 3073, 393984055357021284),
   (151415, true, 72131133930025, 12198, 581962041398168607475),
   (151422, false, 111747, 1, 34158105),
   (151466, true, 281613150, 43, 495548977560),
   (151529, true, 17929477801, 337, 673730920916040),
   (151530, false, 151230, 1, 3706200),
   (151547, false, 136367, 6, 2014043185),
   (151554, true, 9924525, 7, 20741595615),
   (151570, true, 99884630, 13, 964885525800),
   (151590, true, 8236390, 7, 10213123600),
   (151599, false, 176967, 2, 243990747)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints763

#print axioms CongruentPoints763.on_curve
#print axioms CongruentPoints763.indep
#print axioms CongruentPoints763.count
