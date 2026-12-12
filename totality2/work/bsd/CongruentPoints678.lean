/-
  bsd/CongruentPoints678.lean — T39 goal G839: points for congruent curves in 134401–134600 with Tunnell A = 2B
  (n = 134453, 134458, 134461, 134470, 134526, 134545, 134562, 134565, 134589), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints678
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (134453, false, 125732, 9, 3861441710),
   (134458, true, 244310186, 35, 2820316787184),
   (134461, true, 1364637481, 14, 50401671479475),
   (134470, true, 1946330, 1, 2708854800),
   (134526, true, 2639532, 1, 4282778556),
   (134545, true, 819025, 2, 558733425),
   (134562, true, 5385762, 1, 12494967840),
   (134565, false, 257415, 2, 239838075),
   (134589, false, 8699019, 11, 40605251400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints678

#print axioms CongruentPoints678.on_curve
#print axioms CongruentPoints678.indep
#print axioms CongruentPoints678.count
