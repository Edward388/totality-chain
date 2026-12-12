/-
  bsd/CongruentPoints775.lean — T39 goal G848: points for congruent curves in 153801–154000 with Tunnell A = 2B
  (n = 153821, 153823, 153835, 153845, 153861, 153866, 153870, 153874, 153881, 153890, 153894, 153957), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints775
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (153821, true, 181081926725, 509, 75167840122252080),
   (153823, true, 773001432025, 873, 671765350006878020),
   (153835, true, 11975499414390625, 272708, 387273779525920787780625),
   (153845, true, 3522787394281, 3312, 5803901900492074379),
   (153861, true, 1217307, 1, 1332303336),
   (153866, true, 359948, 1, 195228348),
   (153870, true, 298374, 1, 139639032),
   (153874, true, 4165589, 5, 3261656187),
   (153881, true, 1956487, 3, 1933009156),
   (153890, true, 37787520221, 181, 7279849279307319),
   (153894, false, 301788942, 47, 2718643053672),
   (153957, true, 1976475, 1, 2770227360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints775

#print axioms CongruentPoints775.on_curve
#print axioms CongruentPoints775.indep
#print axioms CongruentPoints775.count
