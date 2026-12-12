/-
  bsd/CongruentPoints715.lean — T39 goal G842: points for congruent curves in 141801–142000 with Tunnell A = 2B
  (n = 141814, 141817, 141843, 141882, 141895, 141906, 141934, 141949, 141954, 141985, 141989, 141990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints715
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (141814, true, 483148, 1, 321038172),
   (141817, true, 1902110785360605625, 2425476, 2357521700816356995543274925),
   (141843, false, 32400, 1, 24856740),
   (141882, true, 2319225, 2, 3424567635),
   (141895, true, 68251495, 3, 563757348700),
   (141906, false, 561912384, 167, 92863660372560),
   (141934, true, 202981997, 29, 2339025651009),
   (141949, false, 479132100, 77, 15145433303190),
   (141954, false, 21248850, 13, 51334446240),
   (141985, true, 73565975397721, 10010, 619068219528631152981),
   (141989, true, 37373067, 7, 224480726184),
   (141990, true, 350020140625, 1098, 180625191414045625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints715

#print axioms CongruentPoints715.on_curve
#print axioms CongruentPoints715.indep
#print axioms CongruentPoints715.count
