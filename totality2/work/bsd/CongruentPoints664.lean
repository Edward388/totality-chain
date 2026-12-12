/-
  bsd/CongruentPoints664.lean — T39 goal G836: points for congruent curves in 131601–131800 with Tunnell A = 2B
  (n = 131631, 131669, 131698, 131719, 131767, 131773, 131781, 131786), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints664
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (131631, true, 44104128, 17, 148206409128),
   (131669, true, 1698461666485609, 16850, 69980719003797159769773),
   (131698, true, 139150, 1, 16758720),
   (131719, true, 79953433, 24, 225548634493),
   (131767, true, 133225, 1, 7174440),
   (131773, true, 13995126601, 210, 1506161053123651),
   (131781, true, 487227, 1, 327416544),
   (131786, true, 308898, 1, 155272728)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints664

#print axioms CongruentPoints664.on_curve
#print axioms CongruentPoints664.indep
#print axioms CongruentPoints664.count
