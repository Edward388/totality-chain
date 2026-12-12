/-
  bsd/CongruentPoints1189.lean — T39 goal G904: points for congruent curves in 236601–236800 with Tunnell A = 2B
  (n = 236649, 236665, 236671, 236693, 236717, 236751, 236785, 236786), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1189
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (236649, true, 327273, 1, 129326112),
   (236665, false, 123606665, 57, 8437611455000),
   (236671, true, 44435375209, 340, 7380841107514677),
   (236693, false, 10548275, 201, 31057606750060),
   (236717, true, 3760283331025, 3918, 1875458021990869745),
   (236751, true, 10156005542986081, 204035, 246924268111571081786396),
   (236785, true, 41877504, 7, 260392411392),
   (236786, true, 486132421, 17, 10611721891245)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1189

#print axioms CongruentPoints1189.on_curve
#print axioms CongruentPoints1189.indep
#print axioms CongruentPoints1189.count
