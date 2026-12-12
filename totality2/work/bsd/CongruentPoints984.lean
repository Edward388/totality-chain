/-
  bsd/CongruentPoints984.lean — T39 goal G883: points for congruent curves in 195601–195800 with Tunnell A = 2B
  (n = 195605, 195610, 195611, 195635, 195637, 195641, 195663, 195671, 195674, 195699, 195707, 195734, 195746, 195749, 195762, 195763, 195765, 195773, 195774), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints984
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (195605, true, 340605, 1, 162733500),
   (195610, true, 888537190, 1, 26485818861600),
   (195611, false, 82108543, 28, 1173690586431),
   (195635, false, 13475, 3, 204381100),
   (195637, true, 804707397043225, 18258, 22752338694439784727115),
   (195641, true, 19237967401, 119, 2640511061109480),
   (195663, true, 345350152225, 318, 202616829975775735),
   (195671, true, 488356380625, 1491, 155122614660017600),
   (195674, false, 371522, 9, 9658085912),
   (195699, false, 567, 2, 18639747),
   (195707, true, 1483868, 1, 1791770610),
   (195734, true, 124388957, 17, 1235555509881),
   (195746, true, 51047152483441, 5436, 362369040193516980745),
   (195749, true, 17355184408811929, 128590, 2246240674785090304915467),
   (195762, true, 400948542, 29, 7320429380160),
   (195763, true, 84562853915831041, 487620, 20530003138486298234588161),
   (195765, true, 23031556485, 157, 3417728543365500),
   (195773, true, 1610695012906225, 76874, 44974961941777276328865),
   (195774, false, 673350, 7, 7852338360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints984

#print axioms CongruentPoints984.on_curve
#print axioms CongruentPoints984.indep
#print axioms CongruentPoints984.count
