/-
  bsd/CongruentPoints796.lean — T39 goal G856: points for congruent curves in 158001–158200 with Tunnell A = 2B
  (n = 158002, 158046, 158059, 158070, 158129, 158179, 158195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints796
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (158002, false, 112167, 2, 208307715),
   (158046, true, 2258368, 3, 2636080048),
   (158059, true, 5380771905525025, 175436, 168671107322565477086385),
   (158070, true, 178605, 1, 35139825),
   (158129, true, 2255256405396738769, 1538769, 3339832197373983540690933680),
   (158179, false, 87671699, 41, 2350470338880),
   (158195, true, 21493026025, 262, 2719233471213075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints796

#print axioms CongruentPoints796.on_curve
#print axioms CongruentPoints796.indep
#print axioms CongruentPoints796.count
