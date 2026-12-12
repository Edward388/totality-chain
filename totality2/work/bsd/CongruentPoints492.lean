/-
  bsd/CongruentPoints492.lean — T39 goal G743: points for congruent curves in 97201–97400 with Tunnell A = 2B
  (n = 97205, 97214, 97230, 97241, 97251, 97253, 97279, 97305, 97331, 97347, 97359, 97370, 97383), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints492
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (97205, false, 836405, 3, 234561500),
   (97214, false, 468, 1, 2103036),
   (97230, true, 46351470, 7, 313898270400),
   (97241, false, 441, 1, 2042040),
   (97251, true, 3882417, 2, 7611359679),
   (97253, true, 664198303482025, 75254, 9567751404834524656755),
   (97279, true, 3666209132494441, 185555, 90272039948036844137136),
   (97305, true, 7211100, 1, 19362558150),
   (97331, true, 17802319068, 427, 188346376833042),
   (97347, false, 2414916, 5, 468666198),
   (97359, false, 468452, 63, 264477927482),
   (97370, false, 343850, 3, 472659200),
   (97383, false, 39, 5, 15203916)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints492

#print axioms CongruentPoints492.on_curve
#print axioms CongruentPoints492.indep
#print axioms CongruentPoints492.count
