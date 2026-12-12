/-
  bsd/CongruentPoints843.lean — T39 goal G869: points for congruent curves in 167401–167600 with Tunnell A = 2B
  (n = 167405, 167470, 167489, 167518, 167533, 167542, 167547, 167554), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints843
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (167405, false, 160205, 1, 19439400),
   (167470, false, 204020, 3, 674528500),
   (167489, false, 19663, 4, 375767721),
   (167518, false, 43732, 1, 33816900),
   (167533, true, 6598341, 5, 13096973736),
   (167542, true, 376467041542, 549, 228901123043843840),
   (167547, true, 4372458356236523281, 4981080, 2834462855725035433753187321),
   (167554, false, 18496, 1, 22648080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints843

#print axioms CongruentPoints843.on_curve
#print axioms CongruentPoints843.indep
#print axioms CongruentPoints843.count
