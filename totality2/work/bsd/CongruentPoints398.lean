/-
  bsd/CongruentPoints398.lean — T39 goal G606: points for congruent curves in 78401–78600 with Tunnell A = 2B
  (n = 78407, 78410, 78421, 78422, 78438, 78442, 78445, 78463, 78470, 78483, 78501, 78518, 78521, 78526, 78554, 78574, 78591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints398
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (78407, true, 49093983, 13, 331220738640),
   (78410, true, 14224370653441, 11144, 39105982870967960961),
   (78421, false, 31561775, 24, 181542533095),
   (78422, false, 1251362, 11, 10522166760),
   (78438, true, 421362, 1, 268735320),
   (78442, true, 227500, 1, 101856300),
   (78445, false, 10000, 1, 7780500),
   (78463, false, 4974543, 8, 1530217815),
   (78470, true, 108045, 1, 24413025),
   (78483, false, 1764867, 7, 4539136680),
   (78501, false, 66308, 23, 10693337446),
   (78518, false, 37538, 3, 136720520),
   (78521, false, 789702473, 151, 45153226233024),
   (78526, true, 87362, 1, 11316096),
   (78554, true, 78750, 1, 1558200),
   (78574, true, 152626, 1, 51118320),
   (78591, true, 80937, 1, 5503716)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints398

#print axioms CongruentPoints398.on_curve
#print axioms CongruentPoints398.indep
#print axioms CongruentPoints398.count
