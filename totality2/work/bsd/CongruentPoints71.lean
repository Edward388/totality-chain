/-
  bsd/CongruentPoints71.lean — T39 goal G125: points for congruent curves in 13401–13600 with Tunnell A = 2B
  (n = 13407, 13413, 13414, 13442, 13461, 13470, 13485, 13494, 13501, 13502, 13513, 13515, 13531, 13533, 13539, 13541, 13546, 13549, 13559, 13561, 13566, 13574, 13585, 13593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints71
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (13407, false, 962361, 325, 1389207881088),
   (13413, true, 674475, 7, 124431840),
   (13414, true, 21964, 1, 2577540),
   (13442, false, 5655078, 47, 69319656120),
   (13461, false, 39323427, 1103, 102695822302788),
   (13470, false, 19220, 3, 16594300),
   (13485, false, 6003725, 397, 5207636079100),
   (13494, true, 2334462, 11, 2549232504),
   (13501, false, 15730367, 156, 1301626108063),
   (13502, false, 132307668, 379, 22256460097380),
   (13513, true, 110775625, 79, 755963850600),
   (13515, true, 811801, 2, 729809099),
   (13531, true, 44393225809, 1794, 1815823446256945),
   (13533, true, 159464778353841780625, 3037574, 2013710465726382521999408654575),
   (13539, true, 3818620148641, 14916, 4586252178922474895),
   (13541, true, 14220459, 7, 53566980720),
   (13546, true, 18954, 1, 1825200),
   (13549, true, 82101721, 64, 548232316515),
   (13559, false, 670761, 61, 41317387020),
   (13561, false, 1705775, 12, 1241573095),
   (13566, true, 16758, 1, 1273608),
   (13574, true, 8375158, 21, 16951319792),
   (13585, true, 284089, 1, 151246212),
   (13593, false, 1071225, 29, 11779761420)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints71

#print axioms CongruentPoints71.on_curve
#print axioms CongruentPoints71.indep
#print axioms CongruentPoints71.count
