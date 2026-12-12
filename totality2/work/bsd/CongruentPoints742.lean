/-
  bsd/CongruentPoints742.lean — T39 goal G845: points for congruent curves in 147201–147400 with Tunnell A = 2B
  (n = 147201, 147223, 147238, 147239, 147241, 147246, 147259, 147262, 147279, 147295, 147334, 147371, 147373), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints742
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (147201, true, 61382817, 17, 346690150416),
   (147223, true, 3987291025, 134, 188487625524945),
   (147238, true, 9162734, 5, 25399098648),
   (147239, true, 262841807761, 868, 122164037452720185),
   (147241, false, 64009, 1, 33547800),
   (147246, false, 144342, 1, 11055528),
   (147259, true, 1330672, 3, 137391884),
   (147262, false, 20938, 1, 21092280),
   (147279, true, 166353, 1, 31546152),
   (147295, true, 625450081, 20, 15572324794479),
   (147334, false, 2119931, 5, 4385663997),
   (147371, false, 1240687, 4, 2233439943),
   (147373, true, 100601561981089, 19690, 830506049480382819063)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints742

#print axioms CongruentPoints742.on_curve
#print axioms CongruentPoints742.indep
#print axioms CongruentPoints742.count
