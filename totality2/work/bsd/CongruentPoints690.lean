/-
  bsd/CongruentPoints690.lean — T39 goal G840: points for congruent curves in 136801–137000 with Tunnell A = 2B
  (n = 136822, 136830, 136839, 136843, 136846, 136869, 136910, 136974, 136983), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints690
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (136822, false, 544887, 2, 37800315),
   (136830, false, 74420, 1, 31323500),
   (136839, true, 351612234961, 1218, 170235362559442895),
   (136843, true, 4565313, 4, 8559507615),
   (136846, false, 391988, 3, 731002924),
   (136869, true, 145218009, 10, 1742180453973),
   (136910, false, 136890, 1, 865800),
   (136974, true, 253538874, 43, 187618766760),
   (136983, true, 855393, 2, 607514985)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints690

#print axioms CongruentPoints690.on_curve
#print axioms CongruentPoints690.indep
#print axioms CongruentPoints690.count
