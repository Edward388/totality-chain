/-
  bsd/CongruentPoints376.lean — T39 goal G558: points for congruent curves in 74001–74200 with Tunnell A = 2B
  (n = 74030, 74046, 74059, 74067, 74074, 74081, 74094, 74095, 74102, 74110, 74130, 74165, 74166, 74181, 74185, 74195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints376
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (74030, true, 128413120, 17, 1434832568400),
   (74046, true, 77658, 1, 6523272),
   (74059, true, 11330635942201, 10710, 25239131815064982949),
   (74067, true, 151725, 1, 51579360),
   (74074, true, 105413, 1, 24350403),
   (74081, true, 310249, 2, 51191085),
   (74094, true, 124656, 1, 35393400),
   (74095, true, 30921029020, 443, 4798528950472950),
   (74102, true, 80802, 1, 9157560),
   (74110, false, 800890, 11, 7992995400),
   (74130, true, 2616789, 1, 4231347813),
   (74165, true, 836655625, 32, 24100357870875),
   (74166, true, 74892, 1, 2846844),
   (74181, true, 6455601525, 137, 506479622842440),
   (74185, true, 930077004025, 2124, 836887366251635725),
   (74195, true, 319225, 2, 66435525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints376

#print axioms CongruentPoints376.on_curve
#print axioms CongruentPoints376.indep
#print axioms CongruentPoints376.count
