/-
  bsd/CongruentPoints37.lean — T39 goal G91: points for congruent curves in 6601–6800 with Tunnell A = 2B
  (n = 6622, 6630, 6641, 6645, 6649, 6654, 6657, 6658, 6663, 6670, 6671, 6674, 6681, 6683, 6690, 6695, 6706, 6710, 6726, 6734, 6735, 6745, 6751, 6757, 6765, 6769, 6771, 6774, 6783), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints37
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (6622, false, 1217223, 46, 15400862925),
   (6630, true, 8670, 1, 520200),
   (6641, true, 5498667409, 693, 332148284350660),
   (6645, true, 8831205, 19, 25257246300),
   (6649, true, 2325625, 18, 1336118075),
   (6654, true, 7379286, 25, 16559117784),
   (6657, true, 6397552, 31, 119686420),
   (6658, false, 1251362, 17, 1635091920),
   (6663, true, 5802422973807769, 359170, 437115168665861016700853),
   (6670, true, 1166445, 11, 909549375),
   (6671, false, 99225, 13, 353752560),
   (6674, true, 6216338, 7, 15477475728),
   (6681, true, 23630697, 52, 74050727499),
   (6683, true, 18791489, 20, 80631059487),
   (6690, true, 14620326, 43, 29800401624),
   (6695, true, 1723969, 1, 2263554228),
   (6706, true, 7406, 1, 270480),
   (6710, true, 361669, 1, 217466403),
   (6726, false, 2, 1, 9512),
   (6734, true, 11466, 1, 993720),
   (6735, true, 129560403025, 533, 46629533674117900),
   (6745, true, 102524, 1, 32756418),
   (6751, true, 84196498498225, 111379, 79631186601327676380),
   (6757, true, 140857423145569, 102130, 1447426529129076963753),
   (6765, true, 27905625, 46, 126540847125),
   (6769, true, 23049601, 23, 109317617760),
   (6771, true, 11163, 1, 937692),
   (6774, true, 3121882603225, 8244, 5455698181438200605),
   (6783, false, 947497719, 830, 140847891454179)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 29 := rfl

end CongruentPoints37

#print axioms CongruentPoints37.on_curve
#print axioms CongruentPoints37.indep
#print axioms CongruentPoints37.count
