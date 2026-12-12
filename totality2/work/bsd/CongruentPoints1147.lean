/-
  bsd/CongruentPoints1147.lean — T39 goal G900: points for congruent curves in 228201–228400 with Tunnell A = 2B
  (n = 228215, 228230, 228305, 228326, 228355), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1147
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (228215, true, 754278873660, 1693, 326190626848037250),
   (228230, true, 3096845, 1, 5434962975),
   (228305, false, 5929, 1, 17573556),
   (228326, true, 240818, 1, 37567608),
   (228355, true, 4811805, 1, 10543199400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1147

#print axioms CongruentPoints1147.on_curve
#print axioms CongruentPoints1147.indep
#print axioms CongruentPoints1147.count
