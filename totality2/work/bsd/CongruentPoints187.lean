/-
  bsd/CongruentPoints187.lean — T39 goal G251: points for congruent curves in 36201–36400 with Tunnell A = 2B
  (n = 36210, 36214, 36237, 36239, 36246, 36255, 36278, 36285, 36294, 36295, 36337, 36361, 36366, 36381, 36390, 36395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints187
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (36210, true, 3690240, 1, 7088608800),
   (36214, false, 305762, 3, 62406728),
   (36237, true, 474778725, 103, 6070689990540),
   (36239, true, 83886775, 11, 767266282440),
   (36246, false, 17543316, 23, 32411180340),
   (36255, true, 234892314482809, 65723, 2683161789336502902352),
   (36278, false, 235298, 3, 109801160),
   (36285, true, 892611, 1, 842624784),
   (36294, true, 116058, 1, 37554768),
   (36295, true, 1075369, 3, 1062464572),
   (36337, true, 10168582417, 171, 1019780411641460),
   (36361, true, 580279921, 95, 11528470356156),
   (36366, true, 610566, 1, 476241480),
   (36381, true, 819025, 2, 729423665),
   (36390, false, 28123290, 121, 2821499506800),
   (36395, true, 37845, 1, 2018400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints187

#print axioms CongruentPoints187.on_curve
#print axioms CongruentPoints187.indep
#print axioms CongruentPoints187.count
