/-
  bsd/CongruentPoints1186.lean — T39 goal G904: points for congruent curves in 236001–236200 with Tunnell A = 2B
  (n = 236015, 236054, 236118, 236130, 236138, 236145, 236170, 236171, 236181, 236189, 236190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1186
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (236015, true, 131171209, 23, 460672690452),
   (236054, false, 39015158, 23, 740932736544),
   (236118, false, 8146071, 1070, 771561851565717),
   (236130, true, 22343070, 1, 105606345600),
   (236138, true, 19460574, 5, 81803273832),
   (236145, true, 331695, 1, 134152200),
   (236170, false, 4864475, 31, 500456493075),
   (236171, true, 17916769, 6, 66755746135),
   (236181, false, 1258884, 5, 6472552086),
   (236189, true, 1252037889, 70, 16902928847463),
   (236190, false, 223494, 1, 36115704)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1186

#print axioms CongruentPoints1186.on_curve
#print axioms CongruentPoints1186.indep
#print axioms CongruentPoints1186.count
