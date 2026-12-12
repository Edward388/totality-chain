/-
  bsd/CongruentPoints425.lean — T39 goal G644: points for congruent curves in 83801–84000 with Tunnell A = 2B
  (n = 83830, 83845, 83846, 83855, 83886, 83895, 83902, 83930, 83971), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints425
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (83830, true, 6994358749225, 2058, 18474027418894332725),
   (83845, false, 10404, 1, 8486094),
   (83846, true, 62046153, 22, 369702044517),
   (83855, true, 1406625025, 22, 52733507134425),
   (83886, true, 833776, 3, 323088200),
   (83895, true, 7201404, 5, 18487497042),
   (83902, true, 503874082017583225, 366388, 357581058199858120482058035),
   (83930, false, 2420, 3, 37159100),
   (83971, false, 1241911571, 151, 51352894221720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints425

#print axioms CongruentPoints425.on_curve
#print axioms CongruentPoints425.indep
#print axioms CongruentPoints425.count
