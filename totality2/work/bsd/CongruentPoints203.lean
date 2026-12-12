/-
  bsd/CongruentPoints203.lean — T39 goal G269: points for congruent curves in 39401–39600 with Tunnell A = 2B
  (n = 39405, 39406, 39410, 39422, 39431, 39435, 39455, 39511, 39522, 39531, 39533, 39558, 39559, 39565, 39586), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints203
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (39405, false, 3658559, 20, 29325155489),
   (39406, false, 4275, 1, 2561295),
   (39410, true, 31364410, 27, 70467027400),
   (39422, false, 8307623, 54, 330466530115),
   (39431, true, 6264412, 9, 13488133274),
   (39435, true, 344619, 1, 200977128),
   (39455, true, 3201051186975889, 156995, 172548865109521707459588),
   (39511, true, 780699481, 23, 21805705161240),
   (39522, false, 578676, 5, 609220332),
   (39531, true, 646089617209, 2108, 499761704916710675),
   (39533, true, 419227795352809, 3380, 8583706347751024133877),
   (39558, true, 9151084, 15, 6433212052),
   (39559, true, 907137, 4, 618922689),
   (39565, true, 269334121660551025, 1876554, 119622161673089813135554975),
   (39586, false, 12630338, 41, 232193238816)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints203

#print axioms CongruentPoints203.on_curve
#print axioms CongruentPoints203.indep
#print axioms CongruentPoints203.count
