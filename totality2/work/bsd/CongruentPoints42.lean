/-
  bsd/CongruentPoints42.lean — T39 goal G96: points for congruent curves in 7601–7800 with Tunnell A = 2B
  (n = 7602, 7609, 7611, 7633, 7655, 7658, 7670, 7685, 7689, 7701, 7707, 7721, 7734, 7735, 7747, 7766, 7769, 7779, 7782, 7795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints42
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (7602, false, 30211454, 115, 527057550656),
   (7609, true, 8270983, 31, 11116201152),
   (7611, true, 271803, 1, 141648192),
   (7633, false, 3025, 1, 385440),
   (7655, true, 14326225, 38, 34494162225),
   (7658, false, 2540258, 107, 139681687320),
   (7670, true, 1201850, 11, 837158400),
   (7685, true, 733149, 7, 538620132),
   (7689, false, 480249, 25, 3313626624),
   (7701, true, 1162851, 7, 1186108020),
   (7707, false, 507, 1, 173160),
   (7721, true, 69839449, 41, 573481073880),
   (7734, false, 2036162, 43, 20197588888),
   (7735, true, 48841, 2, 8351811),
   (7747, true, 74725, 1, 20316660),
   (7766, true, 447458, 7, 157463592),
   (7769, true, 208849, 5, 35086632),
   (7779, true, 340707, 1, 198819216),
   (7782, true, 3053522267929225, 377188, 157251638254114562168485),
   (7795, true, 453005, 1, 304852800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints42

#print axioms CongruentPoints42.on_curve
#print axioms CongruentPoints42.indep
#print axioms CongruentPoints42.count
