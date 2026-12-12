/-
  bsd/CongruentPoints431.lean — T39 goal G652: points for congruent curves in 85001–85200 with Tunnell A = 2B
  (n = 85006, 85065, 85070, 85079, 85085, 85090, 85106, 85110, 85115, 85129, 85191, 85195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints431
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (85006, false, 18039398, 29, 293812623624),
   (85065, true, 171735, 1, 61824600),
   (85070, true, 40002000025, 616, 4725118962020925),
   (85079, true, 25340803621225, 3914, 127395878496809303955),
   (85085, true, 715715, 1, 601200600),
   (85090, true, 365257334, 7, 6980236233048),
   (85106, false, 130822031359, 1240, 1124756980157439),
   (85110, true, 262180808972043025, 1051682, 125294521843409074882379225),
   (85115, true, 1102725, 1, 1154524800),
   (85129, true, 14661342025, 366, 1115776139581565),
   (85191, true, 5496182556, 35, 407392868804454),
   (85195, false, 1936, 1, 3747612)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints431

#print axioms CongruentPoints431.on_curve
#print axioms CongruentPoints431.indep
#print axioms CongruentPoints431.count
