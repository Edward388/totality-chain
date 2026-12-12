/-
  bsd/CongruentPoints139.lean — T39 goal G199: points for congruent curves in 26601–26800 with Tunnell A = 2B
  (n = 26606, 26619, 26626, 26638, 26655, 26670, 26697, 26709, 26715, 26718, 26726, 26751, 26782, 26790, 26791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints139
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (26606, false, 10542548, 27, 52861233916),
   (26619, false, 178752, 11, 1359667512),
   (26626, true, 6079982259526081, 319534, 424050680853867101446785),
   (26638, false, 1539, 5, 26125209),
   (26655, true, 906688279900225, 83979, 26708297977195989757100),
   (26670, true, 55470, 1, 11455200),
   (26697, true, 27753, 1, 1263240),
   (26709, true, 24598989, 23, 99871895340),
   (26715, true, 469225, 2, 312973075),
   (26718, false, 8959802, 19, 10688944600),
   (26726, true, 1163225, 2, 1249262595),
   (26751, false, 3755844, 13, 4876812270),
   (26782, true, 1717161264025, 2422, 2240739167823160605),
   (26790, true, 705183765, 23, 18722581888725),
   (26791, true, 122713, 1, 41949888)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints139

#print axioms CongruentPoints139.on_curve
#print axioms CongruentPoints139.indep
#print axioms CongruentPoints139.count
