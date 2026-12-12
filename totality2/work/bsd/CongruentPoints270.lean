/-
  bsd/CongruentPoints270.lean — T39 goal G342: points for congruent curves in 52801–53000 with Tunnell A = 2B
  (n = 52806, 52815, 52823, 52854, 52870, 52895, 52899, 52910, 52915, 52934, 52982, 52989, 52990, 52993), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints270
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (52806, false, 6246942, 29, 109893819672),
   (52815, false, 25702215, 79, 1665990087300),
   (52823, true, 34315722428, 283, 6308324607083070),
   (52854, true, 53868, 1, 2414412),
   (52870, false, 37026, 7, 498441768),
   (52895, true, 469225, 2, 286888275),
   (52899, true, 53067, 1, 971964),
   (52910, true, 4761690025, 142, 320226807364725),
   (52915, true, 9447701004511225, 383244, 522132790716759073885325),
   (52934, false, 13634438, 17, 25616536896),
   (52982, false, 32221139, 25, 43348506609),
   (52989, false, 12699051, 103, 2002787946900),
   (52990, true, 7903210, 3, 22177527400),
   (52993, true, 11864890257025, 13284, 25153929315314225855)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints270

#print axioms CongruentPoints270.on_curve
#print axioms CongruentPoints270.indep
#print axioms CongruentPoints270.count
