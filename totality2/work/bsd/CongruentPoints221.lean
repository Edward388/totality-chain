/-
  bsd/CongruentPoints221.lean — T39 goal G290: points for congruent curves in 43001–43200 with Tunnell A = 2B
  (n = 43010, 43014, 43015, 43026, 43035, 43043, 43054, 43062, 43099, 43127, 43134, 43165, 43194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints221
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (43010, true, 9883885, 9, 29079346175),
   (43014, true, 3068332, 7, 3905986636),
   (43015, true, 1510441, 2, 1844248461),
   (43026, true, 2999094, 5, 4848249672),
   (43035, false, 88935, 2, 43953525),
   (43043, true, 629563, 3, 393763040),
   (43054, false, 5436299, 15, 18694550699),
   (43062, false, 15987, 1, 5055615),
   (43099, true, 1084811, 5, 131178684),
   (43127, true, 107771078251225, 22983, 1093522178905669935640),
   (43134, true, 3894384, 7, 6454941480),
   (43165, true, 181233281, 40, 2255713872321),
   (43194, true, 44652, 1, 2391444)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints221

#print axioms CongruentPoints221.on_curve
#print axioms CongruentPoints221.indep
#print axioms CongruentPoints221.count
