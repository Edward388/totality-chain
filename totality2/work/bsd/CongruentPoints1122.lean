/-
  bsd/CongruentPoints1122.lean — T39 goal G897: points for congruent curves in 223201–223400 with Tunnell A = 2B
  (n = 223234, 223258, 223270, 223295, 223301, 223307, 223311, 223315, 223333, 223355, 223390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1122
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (223234, true, 821250, 1, 716217600),
   (223258, false, 392360850, 379, 635178479638920),
   (223270, true, 4613753641225, 726, 9906957149547324475),
   (223295, true, 559525198861225, 48339, 4779717580866668278400),
   (223301, true, 14410504277689, 6710, 39190416654634062363),
   (223307, false, 38475, 1, 43146720),
   (223311, true, 62013561767161, 11407, 431422377717513601900),
   (223315, false, 1240475, 9, 20098945900),
   (223333, true, 1942830307, 27, 85333981736080),
   (223355, false, 31527155, 81, 8226357485500),
   (223390, false, 50410, 1, 48862200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1122

#print axioms CongruentPoints1122.on_curve
#print axioms CongruentPoints1122.indep
#print axioms CongruentPoints1122.count
