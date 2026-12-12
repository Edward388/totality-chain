/-
  bsd/CongruentPoints447.lean — T39 goal G679: points for congruent curves in 88201–88400 with Tunnell A = 2B
  (n = 88205, 88206, 88213, 88226, 88242, 88255, 88270, 88285, 88314, 88319, 88374, 88382, 88395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints447
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (88205, true, 524969020, 77, 1049349712650),
   (88206, true, 1452025, 4, 411503885),
   (88213, true, 35740218970400569, 296390, 6595984441818998349735003),
   (88226, false, 66532975, 76, 4121058784185),
   (88242, true, 889350, 1, 834566040),
   (88255, true, 1835495, 1, 2483860500),
   (88270, true, 65348530, 1, 528266824800),
   (88285, true, 1656439939378225, 62118, 65974991828879335938175),
   (88314, true, 644805606, 73, 11192710152960),
   (88319, true, 1159543, 3, 909081712),
   (88374, true, 39444262, 21, 38182045616),
   (88382, true, 283318, 1, 143277960),
   (88395, false, 3049805, 63, 612672553900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints447

#print axioms CongruentPoints447.on_curve
#print axioms CongruentPoints447.indep
#print axioms CongruentPoints447.count
