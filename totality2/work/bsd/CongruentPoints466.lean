/-
  bsd/CongruentPoints466.lean — T39 goal G708: points for congruent curves in 92001–92200 with Tunnell A = 2B
  (n = 92001, 92026, 92045, 92059, 92157, 92190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints466
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (92001, false, 1192464, 17, 29005196220),
   (92026, true, 22517801, 10, 97522805451),
   (92045, false, 57600, 1, 17230800),
   (92059, false, 48400, 1, 17227980),
   (92157, true, 184093, 1, 68377400),
   (92190, true, 176890, 1, 63494200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints466

#print axioms CongruentPoints466.on_curve
#print axioms CongruentPoints466.indep
#print axioms CongruentPoints466.count
