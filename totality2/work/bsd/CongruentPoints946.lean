/-
  bsd/CongruentPoints946.lean — T39 goal G880: points for congruent curves in 188001–188200 with Tunnell A = 2B
  (n = 188002, 188094, 188105, 188110, 188123, 188146, 188166, 188185, 188194), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints946
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (188002, true, 54276458, 11, 363053355960),
   (188094, false, 190463, 4, 1310776831),
   (188105, true, 86595401092225, 14309, 721740165070769838600),
   (188110, true, 20581416076, 209, 2707138076702124),
   (188123, true, 108807101, 5, 1133913121224),
   (188146, true, 99435161, 22, 398237819805),
   (188166, false, 15842, 9, 1918363672),
   (188185, true, 12876076305625, 1617, 46169798593561201000),
   (188194, false, 173056, 1, 30763200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints946

#print axioms CongruentPoints946.on_curve
#print axioms CongruentPoints946.indep
#print axioms CongruentPoints946.count
