/-
  bsd/CongruentPoints17.lean — T39 goal G69: points for congruent curves in 2801–3000 with Tunnell A = 2B
  (n = 2805, 2806, 2810, 2814, 2818, 2821, 2822, 2829, 2838, 2839, 2845, 2847, 2849, 2855, 2865, 2870, 2886, 2893, 2894, 2895, 2901, 2910, 2914, 2919, 2926, 2927, 2929, 2945, 2949, 2951, 2953, 2958, 2965, 2982, 2990, 2995, 2999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints17
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (2805, true, 746691, 13, 498518064),
   (2806, true, 57188350, 123, 289778857480),
   (2810, true, 78961, 4, 18239991),
   (2814, true, 7350, 1, 582120),
   (2818, true, 1441602, 17, 1428221760),
   (2821, false, 36517, 17, 155636832),
   (2822, true, 84555586, 165, 324711251416),
   (2829, true, 5567472, 29, 11876809644),
   (2838, true, 61017, 4, 10067805),
   (2839, true, 412262873929, 7519, 243819539349977640),
   (2845, false, 59405, 7, 30738000),
   (2847, true, 88230979369, 5530, 4248735750255347),
   (2849, true, 231361, 6, 99752185),
   (2855, true, 239067213025, 7258, 90861959030742825),
   (2865, true, 93025, 3, 27260900),
   (2870, true, 411845, 11, 142086525),
   (2886, true, 2776332, 11, 4589276796),
   (2893, true, 171875, 7, 40293000),
   (2894, true, 977202, 7, 955773456),
   (2895, true, 27870633025, 2867, 2422271192014700),
   (2901, false, 83667, 7, 33240348),
   (2910, true, 1411350, 1, 1676683800),
   (2914, true, 4923522, 41, 1101463104),
   (2919, true, 9946048, 29, 30396749768),
   (2926, true, 2832102, 31, 568453704),
   (2927, true, 104550625, 119, 981429201600),
   (2929, true, 243049, 9, 26020540),
   (2945, true, 21025, 2, 2525175),
   (2949, true, 11163, 1, 1137528),
   (2951, true, 28565394169, 1285, 4757161763809572),
   (2953, true, 728320575889, 3725, 620576731069322088),
   (2958, true, 2460274, 25, 2546173232),
   (2965, true, 36036995014515625, 2352798, 6090306496230496132458125),
   (2982, true, 105861, 5, 24453891),
   (2990, true, 5290, 1, 317400),
   (2995, true, 4205, 1, 191400),
   (2999, true, 35868121, 89, 160949104680)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 37 := rfl

end CongruentPoints17

#print axioms CongruentPoints17.on_curve
#print axioms CongruentPoints17.indep
#print axioms CongruentPoints17.count
