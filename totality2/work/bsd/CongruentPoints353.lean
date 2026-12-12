/-
  bsd/CongruentPoints353.lean — T39 goal G486: points for congruent curves in 69401–69600 with Tunnell A = 2B
  (n = 69407, 69409, 69414, 69422, 69465, 69479, 69485, 69495, 69509, 69513, 69551, 69569, 69577, 69581, 69589, 69595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints353
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (69407, true, 1974025, 3, 2630980520),
   (69409, true, 2408944561, 23, 118219673122320),
   (69414, true, 95922, 1, 20503656),
   (69422, true, 216428750, 31, 3028950128400),
   (69465, true, 132540, 1, 41094450),
   (69479, true, 21406409218159849, 239475, 3077222561795565439661132),
   (69485, true, 16233332541721, 2886, 65363508271996559819),
   (69495, true, 26802737763483889, 8435, 4388021315023550972848912),
   (69509, false, 15059, 1, 8327220),
   (69513, false, 24162423, 64, 1394526449115),
   (69551, false, 196249, 25, 19256736876),
   (69569, true, 23483781209, 508, 2319859069391325),
   (69577, true, 144312169, 40, 1103179846197),
   (69581, true, 2040489400849, 5214, 1092923804911883345),
   (69589, false, 24336, 1, 10170420),
   (69595, true, 282408025, 22, 4711987812075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints353

#print axioms CongruentPoints353.on_curve
#print axioms CongruentPoints353.indep
#print axioms CongruentPoints353.count
