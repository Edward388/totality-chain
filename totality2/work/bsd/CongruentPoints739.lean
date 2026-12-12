/-
  bsd/CongruentPoints739.lean — T39 goal G845: points for congruent curves in 146601–146800 with Tunnell A = 2B
  (n = 146605, 146630, 146653, 146666, 146671, 146685, 146705, 146710, 146733, 146734, 146746, 146753, 146789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints739
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (146605, true, 219250358481025, 10842, 3236419064096876673575),
   (146630, false, 109120, 131, 831223100400),
   (146653, true, 1967173, 3, 2045859920),
   (146666, false, 18829226, 17, 164782057440),
   (146671, false, 19663, 1, 20381256),
   (146685, true, 28967565, 7, 151032321000),
   (146705, false, 92416, 1, 34636848),
   (146710, true, 63305365, 7, 500428910325),
   (146733, true, 2199529252561, 1870, 3172076388339875441),
   (146734, true, 613312, 1, 466361616),
   (146746, false, 114242, 33, 54014074568),
   (146753, true, 65476531347049, 18305, 349840543905573474468),
   (146789, true, 312468702121, 1290, 108921251477714419)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints739

#print axioms CongruentPoints739.on_curve
#print axioms CongruentPoints739.indep
#print axioms CongruentPoints739.count
