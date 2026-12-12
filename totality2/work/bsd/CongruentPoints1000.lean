/-
  bsd/CongruentPoints1000.lean — T39 goal G885: points for congruent curves in 198801–199000 with Tunnell A = 2B
  (n = 198830, 198867, 198890, 198931, 198939, 198985), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1000
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (198830, true, 8727280, 1, 25775412600),
   (198867, false, 83667, 1, 52184160),
   (198890, true, 4942090, 1, 10977766800),
   (198931, true, 57937444072225, 2364, 440919221009123478095),
   (198939, true, 694083, 1, 553990788),
   (198985, false, 2601, 1, 10147368)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1000

#print axioms CongruentPoints1000.on_curve
#print axioms CongruentPoints1000.indep
#print axioms CongruentPoints1000.count
