/-
  bsd/CongruentPoints81.lean — T39 goal G135: points for congruent curves in 15001–15200 with Tunnell A = 2B
  (n = 15006, 15015, 15022, 15035, 15045, 15047, 15054, 15062, 15067, 15071, 15073, 15074, 15085, 15086, 15087, 15101, 15105, 15106, 15126, 15134, 15135, 15151, 15158, 15169, 15170, 15181, 15185, 15189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints81
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (15006, true, 1845738, 11, 450360072),
   (15015, true, 70785, 1, 18404100),
   (15022, false, 4833927, 22, 11940643155),
   (15035, true, 1264924, 9, 384555682),
   (15045, false, 180894059, 163, 4794240514436),
   (15047, true, 44101914368, 1591, 4668855218277360),
   (15054, false, 1587, 1, 596367),
   (15062, true, 570493225, 76, 13466858828715),
   (15067, true, 1247389, 5, 1328129088),
   (15071, true, 2277844618009, 11564, 1602081410552376195),
   (15073, true, 273136890625, 1169, 142341671660628000),
   (15074, false, 12482, 1, 944208),
   (15085, false, 28792715, 47, 90010407900),
   (15086, false, 4845475, 61, 123105644265),
   (15087, true, 2316348, 11, 2170011150),
   (15101, true, 196318504878990481, 1270990, 86310348629177892308015121),
   (15105, true, 811801, 7, 300461876),
   (15106, false, 623294, 15, 2637851104),
   (15126, false, 3, 1, 26199),
   (15134, true, 46818, 1, 9586368),
   (15135, true, 57977340, 11, 441235720350),
   (15151, true, 9945804767809, 19747, 25232350308953896380),
   (15158, true, 47078317, 43, 259541673105),
   (15169, true, 970225, 3, 946163420),
   (15170, true, 1413721, 4, 1655954781),
   (15181, true, 2094417, 8, 2685191769),
   (15185, true, 41905768539730225, 1133276, 7592890885927781921753175),
   (15189, true, 10742891109, 509, 1036085550667740)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 28 := rfl

end CongruentPoints81

#print axioms CongruentPoints81.on_curve
#print axioms CongruentPoints81.indep
#print axioms CongruentPoints81.count
