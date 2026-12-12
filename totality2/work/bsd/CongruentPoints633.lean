/-
  bsd/CongruentPoints633.lean — T39 goal G821: points for congruent curves in 125401–125600 with Tunnell A = 2B
  (n = 125405, 125419, 125421, 125429, 125430, 125454, 125466, 125510, 125535), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints633
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (125405, false, 96605, 1, 24853200),
   (125419, true, 3426908, 1, 6339611118),
   (125421, true, 35156625001, 316, 6159448429903925),
   (125429, true, 7642958049024169, 180190, 565422440449563203485197),
   (125430, true, 7927715349, 79, 702416081442357),
   (125454, false, 59140686, 47, 2082101107680),
   (125466, true, 476850, 1, 317683080),
   (125510, true, 152460, 1, 33795300),
   (125535, true, 20001030625, 293, 2382901416516500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints633

#print axioms CongruentPoints633.on_curve
#print axioms CongruentPoints633.indep
#print axioms CongruentPoints633.count
