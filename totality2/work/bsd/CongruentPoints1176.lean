/-
  bsd/CongruentPoints1176.lean — T39 goal G903: points for congruent curves in 234001–234200 with Tunnell A = 2B
  (n = 234015, 234030, 234047, 234069, 234070, 234111, 234118, 234146, 234165, 234178, 234186), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1176
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (234015, true, 629257225, 31, 14742423896300),
   (234030, true, 87825630, 13, 734877237600),
   (234047, false, 352836, 5, 3469273038),
   (234069, true, 46652793, 4, 317623475763),
   (234070, true, 4255866169, 134, 43641376106547),
   (234111, true, 12856784344593121, 227106, 500664675639108789825065),
   (234118, false, 1121931, 5, 6084555003),
   (234146, true, 2963158, 1, 5084779128),
   (234165, false, 1454436, 53, 793268059662),
   (234178, true, 37722492332, 137, 7276664818190460),
   (234186, true, 32072350, 3, 181240965080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1176

#print axioms CongruentPoints1176.on_curve
#print axioms CongruentPoints1176.indep
#print axioms CongruentPoints1176.count
