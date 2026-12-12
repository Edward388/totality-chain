/-
  bsd/CongruentPoints722.lean — T39 goal G843: points for congruent curves in 143201–143400 with Tunnell A = 2B
  (n = 143201, 143202, 143206, 143219, 143234, 143255, 143265, 143273, 143281, 143305, 143319, 143323, 143365, 143367, 143383, 143395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints722
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (143201, false, 42849, 1, 28284480),
   (143202, true, 235248, 1, 90525240),
   (143206, false, 52983, 2, 131287611),
   (143219, true, 300702755619, 5, 164894477891940972),
   (143234, true, 225450316, 1, 3385136494740),
   (143255, true, 379680759920, 899, 222810008889768300),
   (143265, true, 5946696802225, 717, 14500413363314478700),
   (143273, false, 64771447, 58, 3843744721245),
   (143281, true, 586341477531121, 57360, 8442514581904354692169),
   (143305, false, 16900, 1, 18499650),
   (143319, false, 39279273, 19, 211049153964),
   (143323, true, 68137644986653225, 657228, 7429631784704484029011115),
   (143365, true, 77560465, 8, 678266266425),
   (143367, false, 139167, 1, 12850740),
   (143383, true, 26799327025, 83, 4384202821347720),
   (143395, true, 1452025, 2, 1607391675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints722

#print axioms CongruentPoints722.on_curve
#print axioms CongruentPoints722.indep
#print axioms CongruentPoints722.count
