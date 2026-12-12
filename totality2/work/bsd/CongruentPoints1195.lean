/-
  bsd/CongruentPoints1195.lean — T39 goal G904: points for congruent curves in 237801–238000 with Tunnell A = 2B
  (n = 237830, 237863, 237867, 237958), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1195
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (237830, false, 11319586, 7, 9320825688),
   (237863, true, 88218867303, 113, 26186934924963960),
   (237867, false, 57180623, 16, 158337707095),
   (237958, true, 1092242, 1, 1114086840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1195

#print axioms CongruentPoints1195.on_curve
#print axioms CongruentPoints1195.indep
#print axioms CongruentPoints1195.count
