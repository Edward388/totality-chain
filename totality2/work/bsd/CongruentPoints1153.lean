/-
  bsd/CongruentPoints1153.lean — T39 goal G900: points for congruent curves in 229401–229600 with Tunnell A = 2B
  (n = 229406, 229411, 229429, 229439, 229442, 229458, 229474, 229505, 229515, 229573), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1153
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (229406, false, 16675667028, 1273, 47958526522982724),
   (229411, true, 17852433769, 180, 2168737569782603),
   (229429, false, 4067748, 31, 444605462994),
   (229439, true, 231361, 1, 14314560),
   (229442, true, 104247551008561, 10380, 1034024478553282176809),
   (229458, true, 1488042, 1, 1793482200),
   (229474, true, 1768457772, 7, 74367513720324),
   (229505, true, 2641030956851259025, 1528384, 4202645378979018067195354425),
   (229515, true, 971025, 2, 311699025),
   (229573, true, 15654335005771225, 33726, 1958355383508986133884885)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1153

#print axioms CongruentPoints1153.on_curve
#print axioms CongruentPoints1153.indep
#print axioms CongruentPoints1153.count
