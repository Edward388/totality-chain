/-
  bsd/CongruentPoints620.lean — T39 goal G820: points for congruent curves in 122801–123000 with Tunnell A = 2B
  (n = 122835, 122845, 122870, 122910, 122969, 122978), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints620
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (122835, true, 137275, 1, 22706900),
   (122845, false, 19593311, 24, 300961609487),
   (122870, true, 191097280, 39, 551579129200),
   (122910, true, 674160, 1, 544257000),
   (122969, false, 5582143, 16, 73197891039),
   (122978, false, 94178, 1, 24269280)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints620

#print axioms CongruentPoints620.on_curve
#print axioms CongruentPoints620.indep
#print axioms CongruentPoints620.count
