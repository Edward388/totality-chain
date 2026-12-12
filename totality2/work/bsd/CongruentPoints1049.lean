/-
  bsd/CongruentPoints1049.lean — T39 goal G890: points for congruent curves in 208601–208800 with Tunnell A = 2B
  (n = 208626, 208630, 208661, 208671, 208714, 208785, 208794), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1049
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (208626, true, 261382, 1, 80505656),
   (208630, true, 223820, 1, 38343900),
   (208661, false, 31179317, 17, 288220793328),
   (208671, false, 1347921, 5, 5851008108),
   (208714, true, 12688236, 7, 26751030900),
   (208785, true, 525625, 1, 349725500),
   (208794, true, 818202, 1, 715597344)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1049

#print axioms CongruentPoints1049.on_curve
#print axioms CongruentPoints1049.indep
#print axioms CongruentPoints1049.count
