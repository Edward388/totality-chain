/-
  bsd/CongruentPoints329.lean — T39 goal G414: points for congruent curves in 64601–64800 with Tunnell A = 2B
  (n = 64605, 64610, 64666, 64695, 64722, 64758, 64770, 64779, 64785, 64790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints329
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (64605, true, 19058475, 17, 16695224100),
   (64610, true, 82810, 1, 14905800),
   (64666, false, 468999, 10, 4416891501),
   (64695, true, 44057295, 23, 184159493100),
   (64722, false, 10932843, 13, 1112383845),
   (64758, true, 18595350, 1, 80186988240),
   (64770, true, 16516350, 1, 67122446400),
   (64779, true, 68403, 1, 5745852),
   (64785, true, 380689, 1, 231458912),
   (64790, true, 9513900, 7, 27663249900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints329

#print axioms CongruentPoints329.on_curve
#print axioms CongruentPoints329.indep
#print axioms CongruentPoints329.count
