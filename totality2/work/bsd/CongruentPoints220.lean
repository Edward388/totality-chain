/-
  bsd/CongruentPoints220.lean — T39 goal G287: points for congruent curves in 42801–43000 with Tunnell A = 2B
  (n = 42833, 42837, 42842, 42845, 42855, 42861, 42882, 42889, 42897, 42911, 42913, 42918, 42933, 42938, 42961), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints220
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (42833, false, 2894143, 148, 1596099092385),
   (42837, true, 65901810348049, 39150, 46048606525135439407),
   (42842, true, 1178054622, 97, 37993383130200),
   (42845, true, 75645, 1, 17146200),
   (42855, false, 1521, 1, 1670292),
   (42861, true, 2840187, 1, 4785980724),
   (42882, false, 419006, 15, 6239614528),
   (42889, true, 2379223, 3, 3621267188),
   (42897, true, 2328835233, 83, 111476445053220),
   (42911, true, 323783, 1, 182613612),
   (42913, true, 61528414440025, 18702, 468048694572299425195),
   (42918, false, 1519127, 6, 347359915),
   (42933, true, 9698931, 5, 30019957704),
   (42938, false, 30840607, 44, 428698909905),
   (42961, false, 14161, 1, 4826640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints220

#print axioms CongruentPoints220.on_curve
#print axioms CongruentPoints220.indep
#print axioms CongruentPoints220.count
