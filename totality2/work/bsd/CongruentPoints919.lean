/-
  bsd/CongruentPoints919.lean — T39 goal G877: points for congruent curves in 182601–182800 with Tunnell A = 2B
  (n = 182617, 182634, 182714, 182726, 182771, 182778, 182795, 182797), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints919
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (182617, true, 16756008025, 113, 2147875793151480),
   (182634, false, 792756, 5, 4003542972),
   (182714, false, 956598775, 214, 257103243054405),
   (182726, true, 13094128453561, 3744, 46466806101919112915),
   (182771, true, 48438440211529, 1932, 337087110404902890565),
   (182778, true, 15764172, 7, 51507890820),
   (182795, true, 972405, 1, 941799600),
   (182797, true, 256216865197758721, 378820, 129009997138089914906816769)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints919

#print axioms CongruentPoints919.on_curve
#print axioms CongruentPoints919.indep
#print axioms CongruentPoints919.count
