/-
  bsd/CongruentPoints1146.lean — T39 goal G900: points for congruent curves in 228001–228200 with Tunnell A = 2B
  (n = 228018, 228034, 228038, 228074, 228091, 228093, 228129, 228135, 228153, 228165, 228179), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1146
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (228018, true, 332682, 1, 139726440),
   (228034, true, 629442, 1, 465459456),
   (228038, true, 42616278, 13, 118757361360),
   (228074, false, 235298, 11, 13386112824),
   (228091, false, 226028475, 1387, 6596940867135660),
   (228093, true, 643107, 1, 482205240),
   (228129, true, 93250113, 17, 636817614048),
   (228135, true, 772935, 1, 649265400),
   (228153, true, 9791119321507225, 41377, 968060803722417897937640),
   (228165, true, 21066864, 1, 96688397988),
   (228179, true, 14097525289, 246, 337211948254285)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1146

#print axioms CongruentPoints1146.on_curve
#print axioms CongruentPoints1146.indep
#print axioms CongruentPoints1146.count
