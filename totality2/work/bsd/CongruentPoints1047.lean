/-
  bsd/CongruentPoints1047.lean — T39 goal G890: points for congruent curves in 208201–208400 with Tunnell A = 2B
  (n = 208219, 208254, 208258, 208273, 208301, 208329, 208349, 208390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1047
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (208219, true, 149614333, 7, 1825776585732),
   (208254, false, 8438618, 19, 217011607496),
   (208258, true, 6710942, 1, 17376648240),
   (208273, true, 175697977, 1, 2328894613500),
   (208301, true, 89710619321761, 11058, 814732659025597985545),
   (208329, true, 2026473, 1, 2869485768),
   (208349, true, 313632234412225, 16402, 5464900745686457757255),
   (208390, false, 81510260, 1153, 2501160778057500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1047

#print axioms CongruentPoints1047.on_curve
#print axioms CongruentPoints1047.indep
#print axioms CongruentPoints1047.count
