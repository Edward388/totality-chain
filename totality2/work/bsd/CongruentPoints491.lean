/-
  bsd/CongruentPoints491.lean — T39 goal G742: points for congruent curves in 97001–97200 with Tunnell A = 2B
  (n = 97014, 97026, 97034, 97041, 97057, 97130, 97151, 97154, 97185, 97194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints491
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (97014, true, 42395118, 17, 207057756312),
   (97026, true, 127308, 1, 29408148),
   (97034, true, 3215984, 1, 5764651320),
   (97041, true, 169142190361, 110, 69561263269466891),
   (97057, true, 132676919, 35, 678244409928),
   (97130, false, 2035220, 63, 549963815500),
   (97151, true, 2449353331681, 1487, 3818567034802810080),
   (97154, false, 65826188126, 855, 6841411476506432),
   (97185, true, 279775, 1, 138768400),
   (97194, true, 2719201, 2, 4437895985)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints491

#print axioms CongruentPoints491.on_curve
#print axioms CongruentPoints491.indep
#print axioms CongruentPoints491.count
