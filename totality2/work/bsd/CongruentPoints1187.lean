/-
  bsd/CongruentPoints1187.lean — T39 goal G904: points for congruent curves in 236201–236400 with Tunnell A = 2B
  (n = 236210, 236319, 236334), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1187
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (236210, true, 8892490, 1, 26508295800),
   (236319, true, 53544213744, 365, 10021796581950972),
   (236334, false, 1683649043, 149, 203905199691199)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 3 := rfl

end CongruentPoints1187

#print axioms CongruentPoints1187.on_curve
#print axioms CongruentPoints1187.indep
#print axioms CongruentPoints1187.count
