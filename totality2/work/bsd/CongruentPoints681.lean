/-
  bsd/CongruentPoints681.lean — T39 goal G839: points for congruent curves in 135001–135200 with Tunnell A = 2B
  (n = 135001, 135051, 135078, 135079, 135102, 135145), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints681
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (135001, true, 573049, 1, 421588440),
   (135051, true, 249501, 1, 104790420),
   (135078, true, 183750, 1, 53398800),
   (135079, true, 62452830097, 628, 8145328715008569),
   (135102, false, 1935753738, 191, 199421935203240),
   (135145, true, 616225, 2, 232214775)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints681

#print axioms CongruentPoints681.on_curve
#print axioms CongruentPoints681.indep
#print axioms CongruentPoints681.count
