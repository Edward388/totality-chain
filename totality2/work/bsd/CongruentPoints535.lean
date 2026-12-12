/-
  bsd/CongruentPoints535.lean — T39 goal G779: points for congruent curves in 105801–106000 with Tunnell A = 2B
  (n = 105845, 105846, 105865, 105870, 105901, 105905, 105909, 105910, 105961, 105982, 105994, 105995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints535
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (105845, true, 79426399798201, 14964, 675610140526052994899),
   (105846, false, 143543, 2, 150907301),
   (105865, false, 2734479, 28, 137173408119),
   (105870, true, 13028430, 7, 43137349200),
   (105901, false, 1758276, 5, 2624627382),
   (105905, true, 714025, 2, 485693325),
   (105909, false, 3204747, 11, 22212207108),
   (105910, false, 11875554, 19, 125239391544),
   (105961, true, 59102119, 23, 144047177400),
   (105982, false, 10982, 1, 11046600),
   (105994, false, 176967, 2, 162076173),
   (105995, true, 2053345, 4, 1658809425)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints535

#print axioms CongruentPoints535.on_curve
#print axioms CongruentPoints535.indep
#print axioms CongruentPoints535.count
