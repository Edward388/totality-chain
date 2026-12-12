/-
  bsd/CongruentPoints597.lean — T39 goal G806: points for congruent curves in 118201–118400 with Tunnell A = 2B
  (n = 118255, 118263, 118266, 118295, 118319, 118326, 118349, 118371, 118398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints597
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (118255, true, 115682006380249, 26931, 834939158014714521032),
   (118263, true, 78684316, 25, 239318347114),
   (118266, false, 51842, 1, 24202808),
   (118295, true, 11322024025, 142, 1177680667212075),
   (118319, true, 3156754225, 66, 174982340552255),
   (118326, true, 131118, 1, 20454408),
   (118349, true, 115934373, 7, 1246735515012),
   (118371, false, 128329872, 41, 1722685819932),
   (118398, false, 98, 1, 1172080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints597

#print axioms CongruentPoints597.on_curve
#print axioms CongruentPoints597.indep
#print axioms CongruentPoints597.count
