/-
  bsd/CongruentPoints988.lean — T39 goal G884: points for congruent curves in 196401–196600 with Tunnell A = 2B
  (n = 196417, 196445, 196469, 196509, 196513, 196555, 196581, 196595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints988
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (196417, true, 782974715448202225, 39564, 692821845388277557663934665),
   (196445, true, 756605, 1, 635548200),
   (196469, true, 19714972, 9, 51671090206),
   (196509, true, 4624797, 1, 9936801504),
   (196513, false, 30625, 1, 33969600),
   (196555, true, 112042225, 22, 626507255775),
   (196581, true, 201243, 1, 19319328),
   (196595, true, 11906605, 1, 41079269400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints988

#print axioms CongruentPoints988.on_curve
#print axioms CongruentPoints988.indep
#print axioms CongruentPoints988.count
