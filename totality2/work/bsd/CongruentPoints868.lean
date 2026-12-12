/-
  bsd/CongruentPoints868.lean — T39 goal G872: points for congruent curves in 172401–172600 with Tunnell A = 2B
  (n = 172430, 172438, 172443, 172465, 172501, 172510, 172515, 172518), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints868
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (172430, false, 4031501620, 241, 582090180981300),
   (172438, true, 268142641942, 279, 138676863298370320),
   (172443, false, 160683647, 64, 8718709025215),
   (172465, true, 382969134025, 651, 232642171951611400),
   (172501, true, 5266933, 1, 12081020952),
   (172510, true, 17609290, 3, 73606832200),
   (172515, true, 230640, 1, 73516500),
   (172518, false, 109443, 1, 44118135)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints868

#print axioms CongruentPoints868.on_curve
#print axioms CongruentPoints868.indep
#print axioms CongruentPoints868.count
