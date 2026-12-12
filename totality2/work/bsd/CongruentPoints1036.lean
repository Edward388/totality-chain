/-
  bsd/CongruentPoints1036.lean — T39 goal G889: points for congruent curves in 206001–206200 with Tunnell A = 2B
  (n = 206065, 206070, 206074, 206078, 206079, 206095, 206141, 206185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1036
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (206065, false, 646416, 89, 1312321552548),
   (206070, true, 3313437481225, 3916, 1813599189788423525),
   (206074, true, 601426, 1, 438181800),
   (206078, true, 761378, 1, 639557520),
   (206079, true, 275867447271, 725, 133257150000541944),
   (206095, false, 178929, 1, 43261056),
   (206141, true, 4786564225, 46, 329780530326105),
   (206185, false, 71579735, 31, 1563182319600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1036

#print axioms CongruentPoints1036.on_curve
#print axioms CongruentPoints1036.indep
#print axioms CongruentPoints1036.count
