/-
  bsd/CongruentPoints583.lean — T39 goal G786: points for congruent curves in 115401–115600 with Tunnell A = 2B
  (n = 115402, 115403, 115430, 115507, 115514, 115527, 115543, 115563, 115566, 115590, 115598), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints583
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (115402, true, 48308719725, 283, 10421754727291215),
   (115403, true, 65817604968025, 19998, 380693143645401860245),
   (115430, true, 190344070, 33, 1971964565200),
   (115507, false, 44100, 1, 22418970),
   (115514, true, 509786, 1, 354516240),
   (115527, true, 664689631225, 2332, 176936638194912115),
   (115543, true, 3953778483877992025, 52611, 7861736781107160384171843820),
   (115563, false, 363, 1, 2201760),
   (115566, true, 476272, 1, 318864104),
   (115590, false, 7290, 1, 9849600),
   (115598, false, 59150, 1, 24155040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints583

#print axioms CongruentPoints583.on_curve
#print axioms CongruentPoints583.indep
#print axioms CongruentPoints583.count
