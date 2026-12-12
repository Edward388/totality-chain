/-
  bsd/CongruentPoints205.lean — T39 goal G271: points for congruent curves in 39801–40000 with Tunnell A = 2B
  (n = 39817, 39830, 39831, 39835, 39889, 39895, 39910, 39934, 39963, 39974, 39990, 39991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints205
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (39817, true, 82194622515625, 4629, 745146575729671314500),
   (39830, true, 22663270, 3, 107877165200),
   (39831, true, 166353, 1, 65875788),
   (39835, true, 1651225, 6, 1051830325),
   (39889, true, 97523633, 49, 181637084112),
   (39895, true, 235225, 2, 83815275),
   (39910, true, 3701025678025, 3416, 7063457323739377275),
   (39934, true, 11823129, 10, 38264423133),
   (39963, false, 131061, 5, 358562988),
   (39974, false, 333775, 4, 315201705),
   (39990, true, 49600, 1, 6534800),
   (39991, true, 671883499225, 2678, 498036438707525355)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints205

#print axioms CongruentPoints205.on_curve
#print axioms CongruentPoints205.indep
#print axioms CongruentPoints205.count
