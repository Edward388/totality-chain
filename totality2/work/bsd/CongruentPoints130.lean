/-
  bsd/CongruentPoints130.lean — T39 goal G189: points for congruent curves in 24801–25000 with Tunnell A = 2B
  (n = 24802, 24815, 24817, 24830, 24845, 24853, 24871, 24886, 24887, 24889, 24901, 24905, 24910, 24913, 24934, 24949, 24973, 24981, 24994, 24995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints130
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (24802, false, 19600, 1, 2127720),
   (24815, true, 81039118721929, 28950, 705095003049765626717),
   (24817, true, 7316208, 7, 19513974180),
   (24830, false, 203813999, 828, 243009509200199),
   (24845, false, 605, 7, 29944200),
   (24853, true, 1340525, 7, 648764220),
   (24871, true, 100793, 2, 5140443),
   (24886, false, 6681983, 312, 6262032480319),
   (24887, true, 92509558208, 1321, 24843904164638760),
   (24889, true, 1418053941901249, 23821, 53397089684666465576040),
   (24901, true, 649893049, 126, 13149953875045),
   (24905, false, 495616, 13, 2942482752),
   (24910, true, 9163701484, 225, 868869619206148),
   (24913, true, 4718287, 1, 10248740040),
   (24934, true, 78750, 1, 20962200),
   (24949, true, 88468565727529, 58590, 208563217176360339917),
   (24973, true, 513419540089, 2340, 354594225319248563),
   (24981, true, 107440383961, 266, 35212150409912405),
   (24994, false, 4187618, 17, 12043948224),
   (24995, true, 367297225, 118, 2249917625475)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints130

#print axioms CongruentPoints130.on_curve
#print axioms CongruentPoints130.indep
#print axioms CongruentPoints130.count
