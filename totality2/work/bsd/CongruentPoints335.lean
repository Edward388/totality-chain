/-
  bsd/CongruentPoints335.lean — T39 goal G430: points for congruent curves in 65801–66000 with Tunnell A = 2B
  (n = 65801, 65846, 65858, 65879, 65895, 65897, 65901, 65962, 65969), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints335
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (65801, true, 8934126978001, 1490, 26700544349538819249),
   (65846, false, 94178, 3, 179552744),
   (65858, true, 61305417, 26, 329997310245),
   (65879, true, 231396993, 14, 3514466099943),
   (65895, false, 15081551, 16, 29349073943),
   (65897, true, 2301289, 5, 2437570212),
   (65901, false, 23395812, 37, 421451296002),
   (65962, true, 63054598, 27, 323878088080),
   (65969, true, 337477601, 23, 6166418015400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints335

#print axioms CongruentPoints335.on_curve
#print axioms CongruentPoints335.indep
#print axioms CongruentPoints335.count
