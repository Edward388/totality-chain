/-
  bsd/CongruentPoints688.lean — T39 goal G840: points for congruent curves in 136401–136600 with Tunnell A = 2B
  (n = 136401, 136402, 136441, 136445, 136451, 136459, 136461, 136502, 136510, 136535, 136542, 136554, 136561), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints688
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (136401, false, 14592, 73, 87805290672),
   (136402, true, 50863698, 7, 359608261200),
   (136441, true, 296844450625, 1428, 56372949370102175),
   (136445, true, 885481, 2, 656141421),
   (136451, true, 49944477275, 403, 10002804620433240),
   (136459, true, 2016630046561, 3690, 1113189865878255191),
   (136461, false, 6023667, 79, 2090173543848),
   (136502, false, 216482, 3, 562655800),
   (136510, true, 1244485, 3, 221178925),
   (136535, false, 139002500, 33, 622304569250),
   (136542, false, 51842, 1, 28761040),
   (136554, true, 247500, 1, 102692700),
   (136561, true, 69692304049, 495, 16138995996792968)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints688

#print axioms CongruentPoints688.on_curve
#print axioms CongruentPoints688.indep
#print axioms CongruentPoints688.count
