/-
  bsd/CongruentPoints740.lean — T39 goal G845: points for congruent curves in 146801–147000 with Tunnell A = 2B
  (n = 146809, 146851, 146855, 146879, 146885, 146890, 146910, 146938, 146965, 146985, 146991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints740
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (146809, false, 27376463, 96, 7077744703639),
   (146851, true, 1043651, 1, 1055578440),
   (146855, true, 1630729, 3, 1219785292),
   (146879, false, 421919, 17, 27570880560),
   (146885, true, 404944989330025, 32234, 7547911880487676068525),
   (146890, true, 18741610, 9, 62688152800),
   (146910, false, 2558535, 16, 60017748525),
   (146938, true, 58236838, 7, 441013578720),
   (146965, true, 138464235, 29, 734475842100),
   (146985, true, 180625, 1, 44616500),
   (146991, true, 19994242801, 358, 947107419591905)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints740

#print axioms CongruentPoints740.on_curve
#print axioms CongruentPoints740.indep
#print axioms CongruentPoints740.count
