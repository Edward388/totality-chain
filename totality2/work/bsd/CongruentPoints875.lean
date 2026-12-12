/-
  bsd/CongruentPoints875.lean — T39 goal G872: points for congruent curves in 173801–174000 with Tunnell A = 2B
  (n = 173805, 173810, 173831, 173842, 173849, 173859, 173881, 173895, 173910, 173935, 173942, 173986, 173994), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints875
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (173805, false, 877805, 3, 1213046900),
   (173810, true, 510734, 1, 343213248),
   (173831, true, 2258368, 3, 2447573912),
   (173842, true, 208658, 1, 52713600),
   (173849, true, 9387478321, 102, 892501074491455),
   (173859, true, 257091, 1, 96028920),
   (173881, true, 3616569, 1, 6869776320),
   (173895, true, 15344075428152025, 28149, 1900612476606198092743700),
   (173910, false, 29126736650, 743, 15612818796396800),
   (173935, true, 321612617881, 1288, 80550407628912579),
   (173942, false, 1534100, 47, 475908595380),
   (173986, false, 164738, 1, 22716624),
   (173994, false, 7557647, 12, 65671221833)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints875

#print axioms CongruentPoints875.on_curve
#print axioms CongruentPoints875.indep
#print axioms CongruentPoints875.count
