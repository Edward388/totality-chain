/-
  bsd/CongruentPoints163.lean — T39 goal G225: points for congruent curves in 31401–31600 with Tunnell A = 2B
  (n = 31414, 31429, 31430, 31445, 31449, 31471, 31481, 31490, 31494, 31510, 31526, 31529, 31535, 31559, 31561, 31567, 31579, 31595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints163
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (31414, true, 934636, 1, 903063540),
   (31429, false, 643858052, 423, 141755865054202),
   (31430, true, 201601, 2, 70761951),
   (31445, true, 555025, 2, 402735825),
   (31449, true, 336633, 1, 194460552),
   (31471, true, 1205753189737849, 73970, 41439365249653865277243),
   (31481, true, 48404037204601, 8680, 336356912150383938099),
   (31490, false, 647566, 13, 4250716848),
   (31494, true, 31581, 1, 416295),
   (31510, true, 629740, 1, 499111500),
   (31526, true, 4542098, 7, 9103160088),
   (31529, true, 30961601, 20, 157340122401),
   (31535, true, 2164688540, 143, 96142038920550),
   (31559, false, 126991, 40, 17994024777),
   (31561, true, 541366365132961, 105625, 9567712896398328995916),
   (31567, true, 1834683795025, 7441, 755615834598958320),
   (31579, true, 10079612, 7, 31621828806),
   (31595, true, 39605, 1, 4752600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints163

#print axioms CongruentPoints163.on_curve
#print axioms CongruentPoints163.indep
#print axioms CongruentPoints163.count
