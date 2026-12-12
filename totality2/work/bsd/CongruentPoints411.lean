/-
  bsd/CongruentPoints411.lean — T39 goal G626: points for congruent curves in 81001–81200 with Tunnell A = 2B
  (n = 81005, 81006, 81011, 81017, 81023, 81030, 81035, 81053, 81055, 81073, 81113, 81121, 81141, 81151, 81165, 81169, 81174, 81185), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints411
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (81005, false, 894916, 13, 12922892598),
   (81006, false, 20713823, 32, 365566169969),
   (81011, false, 1159400907, 673, 1248745752867228),
   (81017, true, 9730836025, 337, 312416777847720),
   (81023, true, 4391050225, 217, 144038660284560),
   (81030, true, 64790256, 19, 465334303896),
   (81035, false, 1669264, 5, 1483116516),
   (81053, false, 24661903, 232, 21664637013495),
   (81055, true, 27644294080, 541, 2359649962059000),
   (81073, true, 17790993, 4, 74841559815),
   (81113, false, 1073296, 5, 1782434892),
   (81121, true, 22323597463485564481, 96719, 105474208225281230117107403520),
   (81141, true, 128316, 1, 35607690),
   (81151, true, 3502540490530225, 201641, 69546533760269504862120),
   (81165, false, 63504, 1, 12737844),
   (81169, true, 39194892529, 678, 2376115761837025),
   (81174, true, 4491628, 1, 9517759732),
   (81185, true, 101400065, 14, 1008423646425)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints411

#print axioms CongruentPoints411.on_curve
#print axioms CongruentPoints411.indep
#print axioms CongruentPoints411.count
