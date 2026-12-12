/-
  bsd/CongruentPoints670.lean — T39 goal G837: points for congruent curves in 132801–133000 with Tunnell A = 2B
  (n = 132810, 132815, 132821, 132855, 132865, 132905, 132951, 132985, 132990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints670
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (132810, true, 346560, 1, 188442000),
   (132815, true, 60269836123225, 9331, 459203523354227548800),
   (132821, false, 36100, 1, 24285990),
   (132855, false, 10404, 1, 13509594),
   (132865, true, 2259634402501393369, 4023033, 1043359325669301924592810628),
   (132905, true, 27804695, 13, 86420692500),
   (132951, true, 570999, 1, 419613480),
   (132985, true, 13602054229344025, 318072, 233372328274101570121475),
   (132990, true, 4667949, 1, 10081213857)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints670

#print axioms CongruentPoints670.on_curve
#print axioms CongruentPoints670.indep
#print axioms CongruentPoints670.count
