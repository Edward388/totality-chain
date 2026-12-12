/-
  bsd/CongruentPoints1046.lean — T39 goal G890: points for congruent curves in 208001–208200 with Tunnell A = 2B
  (n = 208007, 208030, 208034, 208041, 208045, 208070, 208086, 208091, 208097, 208110, 208119, 208154, 208162, 208182), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1046
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (208007, true, 22417575625, 199, 3121666896083400),
   (208030, false, 266940191, 36, 618012248273),
   (208034, true, 3330225, 4, 193071255),
   (208041, true, 28944238600225, 2807, 155469647149753041820),
   (208045, false, 9099005, 7, 13865831400),
   (208070, false, 204020, 1, 18452700),
   (208086, false, 159414, 1, 53398800),
   (208091, true, 229957, 1, 46931976),
   (208097, true, 7020704609226025, 10291, 588259448561327659563480),
   (208110, false, 735, 2, 22568175),
   (208119, true, 91206903036, 541, 20501587551146130),
   (208154, true, 547058, 1, 374187672),
   (208162, false, 67302674, 125, 26677470028176),
   (208182, false, 20954931, 25, 587840833503)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints1046

#print axioms CongruentPoints1046.on_curve
#print axioms CongruentPoints1046.indep
#print axioms CongruentPoints1046.count
