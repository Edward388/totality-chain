/-
  bsd/CongruentPoints578.lean — T39 goal G786: points for congruent curves in 114401–114600 with Tunnell A = 2B
  (n = 114405, 114483, 114485, 114494, 114497, 114510, 114514, 114519, 114530, 114545, 114554), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints578
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (114405, true, 293617678225, 1544, 58929900630551225),
   (114483, false, 9463773, 59, 1225616750820),
   (114485, false, 23362115, 17, 113241347100),
   (114494, true, 180918, 1, 59582328),
   (114497, true, 2054202824993412025, 4167926, 735915210196626757242111195),
   (114510, true, 28898160, 11, 136327069800),
   (114514, true, 5664978, 7, 1853696592),
   (114519, true, 74093793, 23, 367208838108),
   (114530, true, 8991970, 7, 21067878000),
   (114545, false, 16929751, 590, 164061019507443),
   (114554, true, 406802, 1, 248962824)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints578

#print axioms CongruentPoints578.on_curve
#print axioms CongruentPoints578.indep
#print axioms CongruentPoints578.count
