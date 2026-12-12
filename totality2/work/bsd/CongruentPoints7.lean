/-
  bsd/CongruentPoints7.lean — T39 goal G16: points for rank-1 congruent curves in 801–1000 that had none
  (n = 822, 831, 919, 965, 989), found by the C quartic search bsd_quartic.c (box 2·10⁵, Kamiak a2_quart 31933487;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints7
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (822, false, 28803360098, 16579, 38032245511047080),
   (831, true, 1842170802024233041, 13289406, 2492368355248591328245776655),
   (919, true, 267169339269516121, 9195529, 132125195232229649849513400),
   (965, true, 1320647915945519238025, 268747634, 47926413386274889056370795061475),
   (989, false, 904287002427, 54401, 2647150411809093372)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints7

#print axioms CongruentPoints7.on_curve
#print axioms CongruentPoints7.indep
#print axioms CongruentPoints7.count
