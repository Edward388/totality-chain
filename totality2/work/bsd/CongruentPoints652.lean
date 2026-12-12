/-
  bsd/CongruentPoints652.lean — T39 goal G835: points for congruent curves in 129201–129400 with Tunnell A = 2B
  (n = 129259, 129270, 129290, 129301, 129305, 129362, 129363, 129370, 129381), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints652
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (129259, true, 257725, 1, 113192820),
   (129270, true, 144150, 1, 24217200),
   (129290, false, 777035, 3, 763502075),
   (129301, true, 1166716, 3, 90420490),
   (129305, true, 1736429320135225, 31862, 72150796786457980954725),
   (129362, true, 482162, 1, 322528080),
   (129363, false, 175779600, 469, 377252140915980),
   (129370, true, 12119130, 7, 35957958000),
   (129381, false, 1515423, 178, 5046350546601)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints652

#print axioms CongruentPoints652.on_curve
#print axioms CongruentPoints652.indep
#print axioms CongruentPoints652.count
