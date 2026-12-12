/-
  bsd/CongruentPoints392.lean — T39 goal G599: points for congruent curves in 77201–77400 with Tunnell A = 2B
  (n = 77207, 77226, 77231, 77251, 77309, 77330, 77343, 77361, 77366, 77367, 77393), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints392
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (77207, true, 169922855089, 1265, 48089184944365812),
   (77226, false, 1350723, 31, 86237892279),
   (77231, true, 100793, 1, 20561772),
   (77251, true, 196267295440381201, 1572924, 19771501379017568399878265),
   (77309, false, 662596, 5, 1477895958),
   (77330, true, 31864844, 19, 86729178228),
   (77343, false, 1592703, 11, 11638351620),
   (77361, true, 961633235641, 1160, 937464041011078061),
   (77366, true, 2860522, 1, 4836253296),
   (77367, true, 23475449089, 215, 3554855180181188),
   (77393, false, 3629025, 41, 247739550240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints392

#print axioms CongruentPoints392.on_curve
#print axioms CongruentPoints392.indep
#print axioms CongruentPoints392.count
