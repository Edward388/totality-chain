/-
  bsd/CongruentPoints695.lean — T39 goal G840: points for congruent curves in 137801–138000 with Tunnell A = 2B
  (n = 137801, 137821, 137830, 137863, 137885, 137899, 137922, 137973, 137977, 137978, 137982, 137989, 137995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints695
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (137801, true, 269001, 1, 119821680),
   (137821, false, 5311627, 7, 9611641068),
   (137830, true, 191646, 1, 58293144),
   (137863, true, 8843164, 5, 24217808538),
   (137885, false, 2618725, 19, 80439122400),
   (137899, true, 2008693, 1, 2840171208),
   (137922, false, 11892243, 13, 69131770785),
   (137973, true, 3388275, 1, 6231715380),
   (137977, true, 8474327, 7, 14873490960),
   (137978, true, 150822, 1, 23652720),
   (137982, true, 239498688, 29, 3242295136080),
   (137989, true, 2260907401, 128, 988732717275),
   (137995, false, 108900, 1, 27969150)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints695

#print axioms CongruentPoints695.on_curve
#print axioms CongruentPoints695.indep
#print axioms CongruentPoints695.count
