/-
  bsd/CongruentPoints426.lean — T39 goal G645: points for congruent curves in 84001–84200 with Tunnell A = 2B
  (n = 84009, 84070, 84082, 84101, 84109, 84134, 84135, 84151, 84167, 84170, 84174, 84183), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints426
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (84009, false, 41, 1, 537920),
   (84070, true, 436870, 1, 283357200),
   (84082, false, 2039184, 5, 728619864),
   (84101, false, 40293, 1, 14818056),
   (84109, true, 2440854025, 96, 114347902982885),
   (84134, false, 4887983, 24, 106595383769),
   (84135, true, 333775, 1, 186605900),
   (84151, false, 1942633188, 527, 1026527097214806),
   (84167, true, 147033, 1, 46228440),
   (84170, true, 14914924, 3, 57526861868),
   (84174, false, 507, 1, 1895283),
   (84183, false, 3507108, 7, 4066685370)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints426

#print axioms CongruentPoints426.on_curve
#print axioms CongruentPoints426.indep
#print axioms CongruentPoints426.count
