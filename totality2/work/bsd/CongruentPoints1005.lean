/-
  bsd/CongruentPoints1005.lean — T39 goal G885: points for congruent curves in 199801–200000 with Tunnell A = 2B
  (n = 199805, 199810, 199815, 199841, 199849, 199861, 199870, 199921, 199954, 199955, 199977, 199995), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1005
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (199805, true, 214245, 1, 35790300),
   (199810, true, 7331490, 1, 19843899600),
   (199815, true, 448935, 1, 269361000),
   (199841, true, 118505713, 9, 1277965608992),
   (199849, true, 2672993401, 115, 20643448054476),
   (199861, true, 1203881809, 66, 28850646232655),
   (199870, true, 1166445, 1, 1241153025),
   (199921, true, 10192942801611025, 27552, 1028966504934419399012615),
   (199954, true, 2280754, 1, 3431169840),
   (199955, true, 1125461, 1, 1174981284),
   (199977, true, 23253525537, 41, 3545584374901140),
   (199995, false, 4329531759, 412, 2215506820504761)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1005

#print axioms CongruentPoints1005.on_curve
#print axioms CongruentPoints1005.indep
#print axioms CongruentPoints1005.count
