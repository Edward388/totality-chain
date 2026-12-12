/-
  bsd/CongruentPoints800.lean — T39 goal G856: points for congruent curves in 158801–159000 with Tunnell A = 2B
  (n = 158802, 158810, 158834, 158845, 158862, 158865, 158882, 158894, 158953, 158957, 158969, 158991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints800
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (158802, true, 63361998, 1, 504361504080),
   (158810, false, 40000, 1, 30738000),
   (158834, true, 3751969, 4, 5346555825),
   (158845, true, 42917606125591201, 355300, 7860910324383863199426801),
   (158862, true, 399562, 1, 231745960),
   (158865, true, 20762721, 2, 94563361431),
   (158882, false, 334527632, 49, 3353376322920),
   (158894, false, 31948506, 1649, 2442159840398040),
   (158953, false, 2113445999, 720, 3786922403811001),
   (158957, false, 2033476, 5, 4868710518),
   (158969, false, 68231, 1, 37505040),
   (158991, true, 74963959697929, 5365, 647840409193506835592)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints800

#print axioms CongruentPoints800.on_curve
#print axioms CongruentPoints800.indep
#print axioms CongruentPoints800.count
