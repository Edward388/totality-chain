/-
  bsd/CongruentPoints1141.lean — T39 goal G899: points for congruent curves in 227001–227200 with Tunnell A = 2B
  (n = 227001, 227022, 227031, 227055, 227094, 227103, 227105, 227129, 227155), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1141
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (227001, false, 1037153, 3, 1792569896),
   (227022, false, 61347, 1, 54137655),
   (227031, false, 211071, 4, 1666038465),
   (227055, true, 5887408957679209, 70811, 443210767512348665906848),
   (227094, false, 61206, 1, 54103680),
   (227103, true, 7034742528, 7, 590026838646960),
   (227105, true, 47704238569, 399, 6797121844255028),
   (227129, true, 9157150249, 137, 775528841110920),
   (227155, true, 970225, 2, 335111775)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1141

#print axioms CongruentPoints1141.on_curve
#print axioms CongruentPoints1141.indep
#print axioms CongruentPoints1141.count
