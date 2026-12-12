/-
  bsd/CongruentPoints517.lean — T39 goal G772: points for congruent curves in 102201–102400 with Tunnell A = 2B
  (n = 102201, 102205, 102278, 102290, 102291, 102338, 102374), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints517
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (102201, true, 10018833, 8, 24021361287),
   (102205, false, 718205, 3, 487052900),
   (102278, false, 7061282, 9, 11513083960),
   (102290, true, 9870985, 6, 28773921275),
   (102291, true, 405741, 1, 250099920),
   (102338, false, 37538, 1, 18445680),
   (102374, false, 28322, 1, 16556232)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints517

#print axioms CongruentPoints517.on_curve
#print axioms CongruentPoints517.indep
#print axioms CongruentPoints517.count
