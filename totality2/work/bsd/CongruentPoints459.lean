/-
  bsd/CongruentPoints459.lean — T39 goal G701: points for congruent curves in 90601–90800 with Tunnell A = 2B
  (n = 90649, 90654, 90691, 90695, 90706, 90743, 90799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints459
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (90649, true, 318586801, 25, 5595816357924),
   (90654, false, 60301556, 233, 38214701430220),
   (90691, true, 95339025, 8, 929179756665),
   (90695, true, 2714931025, 89, 136419198663300),
   (90706, true, 7632262, 9, 5708931976),
   (90743, true, 4117147225, 7, 264176597631960),
   (90799, true, 20849351399881, 7191, 92754970745218075180)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints459

#print axioms CongruentPoints459.on_curve
#print axioms CongruentPoints459.indep
#print axioms CongruentPoints459.count
