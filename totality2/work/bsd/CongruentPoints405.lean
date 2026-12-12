/-
  bsd/CongruentPoints405.lean — T39 goal G617: points for congruent curves in 79801–80000 with Tunnell A = 2B
  (n = 79815, 79834, 79838, 79841, 79846, 79865, 79898, 79926, 79954, 79970, 79998), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints405
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (79815, true, 603439225, 42, 14414361119675),
   (79834, false, 4873442, 17, 49784298648),
   (79838, true, 87362, 1, 10483440),
   (79841, true, 15939517255743601, 247831, 1914788524364696219999760),
   (79846, true, 10286666, 11, 11327434560),
   (79865, true, 75781986931225, 21716, 572461010845749219075),
   (79898, true, 26419302, 1, 135793825440),
   (79926, false, 19394606, 59, 1222291572040),
   (79954, true, 211740494, 31, 2871083495280),
   (79970, false, 42906875, 27, 258524349875),
   (79998, true, 80802, 1, 3232080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints405

#print axioms CongruentPoints405.on_curve
#print axioms CongruentPoints405.indep
#print axioms CongruentPoints405.count
