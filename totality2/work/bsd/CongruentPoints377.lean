/-
  bsd/CongruentPoints377.lean — T39 goal G561: points for congruent curves in 74201–74400 with Tunnell A = 2B
  (n = 74218, 74222, 74245, 74255, 74269, 74271, 74283, 74310, 74315, 74345, 74354, 74379, 74391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints377
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (74218, true, 15533750, 7, 59521528800),
   (74222, false, 2619718, 13, 19854649320),
   (74245, true, 35563355, 13, 198443520900),
   (74255, true, 69189697018029025, 10858, 18199612438690770022422825),
   (74269, true, 122525, 1, 34110960),
   (74271, true, 392673, 1, 241621632),
   (74283, false, 1350723, 13, 14505436440),
   (74310, true, 435503683125625, 60264, 7133037958351473986125),
   (74315, true, 2652260609, 136, 116817321130623),
   (74345, true, 4648357560025, 5332, 8925895280886456675),
   (74354, true, 314608, 1, 171464328),
   (74379, true, 240267, 1, 111986496),
   (74391, true, 1778561929, 110, 64691877309533)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints377

#print axioms CongruentPoints377.on_curve
#print axioms CongruentPoints377.indep
#print axioms CongruentPoints377.count
