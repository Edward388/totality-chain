/-
  bsd/CongruentPoints1045.lean — T39 goal G889: points for congruent curves in 207801–208000 with Tunnell A = 2B
  (n = 207815, 207830, 207842, 207861, 207862, 207885, 207930, 207955, 207959, 207966), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1045
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (207815, true, 26629601, 8, 119051988399),
   (207830, false, 51030, 1, 45511200),
   (207842, true, 17245640540120500561, 5221260, 67641682878091011435504801191),
   (207861, true, 230187, 1, 47446776),
   (207862, true, 35496631989025, 8918, 187150607575066064145),
   (207885, true, 346560, 1, 163236600),
   (207930, true, 550656, 1, 378369504),
   (207955, true, 1990000, 1, 2791870500),
   (207959, true, 88133578129, 513, 20508604769274580),
   (207966, true, 209484, 1, 11521620)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1045

#print axioms CongruentPoints1045.on_curve
#print axioms CongruentPoints1045.indep
#print axioms CongruentPoints1045.count
