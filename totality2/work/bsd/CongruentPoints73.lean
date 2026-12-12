/-
  bsd/CongruentPoints73.lean — T39 goal G128: points for congruent curves in 13801–14000 with Tunnell A = 2B
  (n = 13801, 13826, 13830, 13838, 13841, 13845, 13846, 13855, 13871, 13886, 13890, 13895, 13921, 13926, 13930, 13949, 13951, 13974, 13981), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints73
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (13801, true, 65499653041, 2178, 524507102717185),
   (13826, true, 833776, 1, 761227320),
   (13830, false, 576, 1, 331632),
   (13838, true, 78450274, 75, 86590096768),
   (13841, true, 6556595542225, 10192, 16380098914991831655),
   (13845, true, 786396, 7, 352698606),
   (13846, false, 139167, 4, 64302063),
   (13855, true, 243049, 3, 102851632),
   (13871, true, 1590121, 7, 1812737940),
   (13886, true, 1819066, 9, 1928209960),
   (13890, true, 1286214, 5, 1404545688),
   (13895, true, 3940225, 3, 7817406400),
   (13921, true, 332813795761825921, 4832760, 41011205518078176682406719),
   (13926, true, 18150, 1, 1568160),
   (13930, true, 2673566, 11, 3393360936),
   (13949, false, 139876, 5, 119471682),
   (13951, true, 61925824801, 593, 15361745995245600),
   (13974, false, 776258, 19, 4391646616),
   (13981, true, 151900, 3, 33164110)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints73

#print axioms CongruentPoints73.on_curve
#print axioms CongruentPoints73.indep
#print axioms CongruentPoints73.count
