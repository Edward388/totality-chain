/-
  bsd/CongruentPoints16.lean — T39 goal G68: points for congruent curves in 2601–2800 with Tunnell A = 2B
  (n = 2605, 2607, 2611, 2631, 2639, 2669, 2670, 2671, 2679, 2685, 2698, 2701, 2702, 2703, 2706, 2710, 2717, 2726, 2730, 2735, 2742, 2751, 2758, 2774, 2777), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints16
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (2605, true, 1357225, 2, 1581120525),
   (2607, false, 7166148, 181, 227827914930),
   (2611, true, 139129, 6, 38260475),
   (2631, true, 58872980074129, 21378, 451630673994611880145),
   (2639, true, 21025, 2, 2636535),
   (2669, false, 93636, 13, 135017910),
   (2670, true, 3208005, 19, 5480341875),
   (2671, true, 3568321, 7, 6736022880),
   (2679, false, 142655268, 277, 1767653779626),
   (2685, true, 20603760, 71, 70512588900),
   (2698, true, 6498, 1, 476520),
   (2701, true, 197173, 1, 87544812),
   (2702, true, 59150, 1, 14370720),
   (2703, true, 1536698748, 329, 59137843825710),
   (2706, true, 19602, 1, 2718144),
   (2710, true, 6773290, 41, 13045208400),
   (2717, false, 2007837, 67, 17046587220),
   (2726, true, 61562621, 23, 482899185015),
   (2730, true, 3150, 1, 88200),
   (2735, true, 748225, 3, 646864300),
   (2742, true, 7350, 1, 584640),
   (2751, true, 28672, 1, 4832576),
   (2758, false, 1398663, 58, 10847132205),
   (2774, true, 900601, 18, 54382445),
   (2777, true, 120495765625, 6424, 12922792024594125)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 25 := rfl

end CongruentPoints16

#print axioms CongruentPoints16.on_curve
#print axioms CongruentPoints16.indep
#print axioms CongruentPoints16.count
